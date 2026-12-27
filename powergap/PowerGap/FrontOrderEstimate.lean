/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathEstimate.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FrontOrderBudget

/-! Uniform control with a remaining allowance of repetitions shared by all lower tensor orders. -/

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

def OrderMove (b : OrthonormalBasis D ℝ E) (s : Finset A) (U : A → Rot E)
    (V : Rot E) (t : ℕ) (μ : ℝ) (q : ℕ) : Prop :=
  ∀ {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F), Fintype.card I ≤ q →
    ∀ (r : ℕ) (X : F), ‖X‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε →
    (tower t 5)^r*ε ≤ μ →
    (∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ ε) →
    ‖X - liftRot b c V X‖ ≤ orderLoss t q r

omit [FiniteDimensional ℝ E] in
theorem OrderMove.six (prev : OrderMove b s U V t μ q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ q)
    (r : ℕ) (X : F) (n : ‖X‖ ≤ 6) {ε : ℝ} (ep : 0 ≤ ε)
    (pay : (tower t 5)^r*ε ≤ μ)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ 2*ε) :
    ‖X - liftRot b c V X‖ ≤ 6*orderLoss t q r := by
  have y : ‖(1/6:ℝ) • X‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]; linarith
  have e := prev c ord r _ y ε ep pay fun W hW => by
    rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
    linarith only [fix W hW,ep]
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)] at e
  linarith only [e]

theorem order_zero (v : Admissible Q J K V) :
    OrderMove b s U V t μ 0 := by
  intro I F _ _ _ _ _ c ord r X _ _ _ _ _
  have z : (univ : Finset I) = ∅ := Finset.card_eq_zero.mp (by rw [card_univ]; omega)
  apply (telescope_slots b c Q v.fix X).trans
  rw [z,sum_empty]
  exact (order_positive _ _ _).le

end Front
end BGT.Gap.Power.Rotations
