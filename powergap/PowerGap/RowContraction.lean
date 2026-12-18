/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleMove

/-! Contract the tensor against a product of row lists. Its total squared norm and output covariance are both computed from the row Gram matrices. -/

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

def rowEval (v : (I → D) → E) (w : I → M → D → ℝ) (z : I → M) : E :=
  mix (fun x => ∏ i, w i (z i) (x i)) v

def rowGram (w : I → M → D → ℝ) (x y : I → D) :=
  ∏ i, ∑ m, w i m (x i) * w i m (y i)

omit [Fintype D] in
theorem rowGram_sum (w : I → M → D → ℝ) (x y : I → D) :
    ∑ z : I → M, (∏ i, w i (z i) (x i)) * (∏ i, w i (z i) (y i)) = rowGram w x y := by
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i m => w i m (x i) * w i m (y i))).symm

theorem row_energy (v : (I → D) → E) (w : I → M → D → ℝ) :
    ∑ z, ‖rowEval v w z‖^2 = quad (rowGram w) v := by
  simp only [rowEval,mix_sq,quad]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul,rowGram_sum]

theorem row_covariance (v : (I → D) → E) (w : I → M → D → ℝ) :
    raw (rowEval v w) = mix (fun p => rowGram w p.1 p.2) (pairs v) := by
  simp only [raw,rowEval,mix,pairs,Fintype.sum_prod_type,sum_tmul]
  simp only [tmul_sum,smul_tmul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← Finset.sum_smul,rowGram_sum]

def basicRow (u : I → Table M D) (i : I) (m : M) (x : D) := signAt (u i) (m,x)

omit [Fintype M] in
theorem basicRow_test (v : (I → D) → E) (b : OrthonormalBasis D ℝ E)
    (u : I → Table M D) (z : I → M) :
    rowEval v (basicRow u) z = test b v (fun i => signedRow b (u i) (z i)) := by
  simp only [rowEval,basicRow,mix,test,row_inner]

theorem basic_covariance [Nonempty M] (v : (I → D) → E) (u : I → Table M D) :
    raw (rowEval v (basicRow u)) = (Fintype.card (I → M):ℝ) • sampled u v := by
  rw [row_covariance]
  simp only [sampled,mix,smul_sum,smul_smul,Fintype.card_fun,Nat.cast_pow]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  simp only [rowGram,basicRow,weight,gram,prod_div_distrib,prod_const,card_univ]
  rw [mul_div_cancel₀ _ (by positivity)]

end Sketch
end BGT.Gap.Power.Rotations
