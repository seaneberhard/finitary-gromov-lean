/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairSample

/-! A list of signed probes controls the motion of every column of its Gram matrix. The loss is linear in the input dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {M D E : Type} [Fintype M] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Rot E} {δ : ℝ}

theorem sign_norm {X : Type} (u : X → Bool) (x : X) :
    ‖signAt u x‖ = 1 := by unfold signAt; split <;> simp

def signedRow (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) : E :=
  ∑ x, signAt u (j,x) • b x

def probe (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) : E :=
  (Fintype.card D : ℝ)⁻¹ • signedRow b u j

def column (b : OrthonormalBasis D ℝ E) (u : Table M D) (y : D) : E :=
  (Fintype.card M : ℝ)⁻¹ • ∑ j, signAt u (j,y) • signedRow b u j

omit [Fintype M] in
theorem row_norm (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) :
    ‖signedRow b u j‖ ≤ Fintype.card D := by
  unfold signedRow
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul,sign_norm,b.orthonormal.norm_eq_one,sum_const,card_univ,
    nsmul_eq_mul,mul_one]

omit [Fintype M] in
theorem probe_norm [Nonempty D] (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) :
    ‖probe b u j‖ ≤ 1 := by
  rw [probe,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
  exact row_norm b u j

omit [Fintype M] in
theorem row_inner (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) (x : D) :
    ⟪signedRow b u j,b x⟫ = signAt u (j,x) := by
  classical
  simp [signedRow,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

theorem column_inner (b : OrthonormalBasis D ℝ E) (u : Table M D) (y x : D) :
    ⟪column b u y,b x⟫ = gram u x y := by
  simp only [column,real_inner_smul_left,sum_inner,row_inner,gram,div_eq_inv_mul]
  simp only [mul_comm (signAt u (_,y))]

omit [Fintype D] in
theorem avg_row [Nonempty M] (u : Table M D) (y : D) (f : M → E)
    (small : ∀ j, ‖f j‖ ≤ δ) :
    ‖(Fintype.card M : ℝ)⁻¹ • ∑ j, signAt u (j,y) • f j‖ ≤ δ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul,sign_norm,one_mul,sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun j _ => small j))

theorem column_norm [Nonempty M] (b : OrthonormalBasis D ℝ E) (u : Table M D) (y : D) :
    ‖column b u y‖ ≤ Fintype.card D := avg_row u y _ (row_norm b u)

theorem column_change [Nonempty M] [Nonempty D]
    (b : OrthonormalBasis D ℝ E) (u : Table M D) (y : D)
    (fix : ∀ j, ‖V (probe b u j)-probe b u j‖ ≤ δ) :
    ‖V (column b u y)-column b u y‖ ≤ Fintype.card D * δ := by
  simp only [column,map_smul,map_sum,← smul_sub,← sum_sub_distrib]
  apply avg_row
  intro j
  have k := fix j
  rw [probe,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at k
  exact k

end Sketch
end BGT.Gap.Power.Rotations
