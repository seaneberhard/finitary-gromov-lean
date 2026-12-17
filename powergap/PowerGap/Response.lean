/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeRows

/-! A coordinate description of tensor testing and its continuity on tuples of bounded vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ε δ C : ℝ}

theorem product_change (s : Finset I) (f g : I → ℝ)
    (dp : 0 ≤ δ) (cp : 0 ≤ C)
    (left : ∀ i, |f i| ≤ C) (right : ∀ i, |g i| ≤ C)
    (change : ∀ i, |f i-g i| ≤ C*δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * δ * C^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ne ih =>
    rw [prod_insert ne,prod_insert ne,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,pow_succ]
    have a : |∏ j ∈ s, f j| ≤ C^s.card := by
      rw [abs_prod]
      exact (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => left j).trans_eq
        (prod_const _)
    have e : f i*(∏ j ∈ s, f j) - g i*(∏ j ∈ s, g j) =
        (f i-g i)*(∏ j ∈ s, f j)+g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (change i) a (abs_nonneg _) (by positivity))
      (mul_le_mul (right i) ih (abs_nonneg _) cp)).trans_eq (by ring)

variable [Fintype I] [DecidableEq I] [Fintype D]

def test (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (z : I → E) :=
  ∑ x, (∏ i, ⟪z i,b (x i)⟫) • v x

theorem test_change (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) {z w : I → E}
    (dp : 0 ≤ δ) (cp : 0 ≤ C)
    (left : ∀ i, ‖z i‖ ≤ C) (right : ∀ i, ‖w i‖ ≤ C)
    (change : ∀ i, ‖z i-w i‖ ≤ C*δ) :
    ‖test b v z - test b v w‖ ≤
      Fintype.card (I → D) * (Fintype.card I * δ * C^Fintype.card I) := by
  unfold test
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← card_univ (α := I → D),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  have h : ‖v x‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (single_le_sum (f := fun y => ‖v y‖^2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans norm
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) h).trans ?_
  have small (y : E) (i : I) : |⟪y,b (x i)⟫| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.norm_eq_one,mul_one])
  have p := product_change univ (fun i => ⟪z i,b (x i)⟫) (fun i => ⟪w i,b (x i)⟫)
    dp cp (fun i => (small _ _).trans (left i)) (fun i => (small _ _).trans (right i))
    (fun i => by rw [← inner_sub_left]; exact (small _ _).trans (change i))
  rwa [card_univ] at p

end Sketch
end BGT.Gap.Power.Rotations
