/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathTransfer.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FrontOrderExact

/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Front
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}


theorem order_invariant (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t (clockAt t η 6) (tower t 22825000)⁻¹)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ t^13350000)
    (X : F) (n : ‖X‖ ≤ 1)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ clockAt t η 5)
    (v : Admissible Q J K V) :
    ‖X - liftRot b c V X‖ ≤ (tower t 22820000)⁻¹ := by
  have l := a.big
  have big : 6000001 ≤ t := by omega
  have ep := (a.positive 5).le
  have cost : (tower t 5)^(4*t^22825000)*clockAt t η 5 ≤ clockAt t η 6 := by
    rw [show (6:ℕ)=5+1 by decide,clock_add,pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (order_cycles big) ep
  exact (order_move b a step v ord c le_rfl _ X n _ ep cost fix).trans (order_exact big ord)

end Front
end BGT.Gap.Power.Rotations
