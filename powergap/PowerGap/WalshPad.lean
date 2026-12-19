/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshMean
public import PowerGap.PaddedEnergy

/-! The deterministic repetitions also pay for the appended coordinate probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem walsh_pad_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (x y : I → D) :
    (univ.expect fun u : I → Table M D => rowGram (paddedRow (taggedRows f u)) x y) =
      (Fintype.card (M × (L → Bool))+1:ℝ) ^ Fintype.card I * diag x y := by
  simp only [rowGram,taggedRows,padded_inner]
  rw [mean_prod (fun i (w : Table M D) =>
    Fintype.card (M × (L → Bool)) * gram (tagged f w) (x i) (y i) + diag (x i) (y i))]
  simp only [expect_add_distrib,← mul_expect,mean_tagged M h,Fintype.expect_const,
    ← add_one_mul,prod_mul_distrib,diag_prod,prod_const,card_univ]

theorem walsh_pad_total (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f)
    (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => padEnergy (taggedRows f u) v) =
      (Fintype.card (M × (L → Bool))+1:ℝ) ^ Fintype.card I * ∑ x, ‖v x‖^2 := by
  simp only [padEnergy,row_energy,quad,expect_sum_comm,← expect_mul,walsh_pad_mean M h, mul_assoc]
  simp [diag,ite_mul,mul_sum]

theorem walsh_pad_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f)
    {v : (I → D) → E} (n : ∑ x, ‖v x‖^2 ≤ 1)
    (fit : (Fintype.card I:ℝ)*(2 / Fintype.card (M × (L → Bool))) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => padEnergy (taggedRows f u) v) ≤
      2*Fintype.card (I → M × (L → Bool)) := by
  have a : (Fintype.card I:ℝ)*(1 / Fintype.card (M × (L → Bool))) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans fit
  rw [walsh_pad_total M h,Fintype.card_fun,Nat.cast_pow]
  refine (mul_le_of_le_one_right (by positivity) n).trans ?_
  rw [show (Fintype.card (M × (L → Bool))+1:ℝ) = (1+1/Fintype.card (M × (L → Bool))) * Fintype.card (M × (L → Bool)) by
    rw [add_mul,one_mul,one_div,inv_mul_cancel₀ (by positivity)],mul_pow]
  exact mul_le_mul_of_nonneg_right ((short_power _ (by positivity) a).trans
    (by linarith only [a])) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
