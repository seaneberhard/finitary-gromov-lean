/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathMotion.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FrontOrderBranch

/-! Induct on tensor order. Each call passes its remaining precision allowance to every lower-order coefficient. -/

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

theorem order_step (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 22825000)⁻¹)
    (v : Admissible Q J K V) (qmax : q+1 ≤ t^13350000)
    (prev : OrderMove b s U V t μ q) : OrderMove b s U V t μ (q+1) := by
  intro I F _ _ _ _ _ c ord r X n ε ep cost fix
  have size := ord.trans qmax
  apply (telescope_slots b c Q v.fix X).trans
  have l := a.big
  have big : 6000001 ≤ t := by omega
  have d := (dim_ceiling l a.dim).trans (tower_mono big (by decide : 3 ≤ 4))
  have k : (Fintype.card (I × UnitIndex J K):ℝ) ≤ tower t 4 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans ((a.insertion_cost size).2.trans d)
  have c₁ := (dim_ceiling l (size.trans (Nat.pow_le_pow_right a.room.1
    (by decide : (13350000:ℕ) ≤ 58260000)))).trans (tower_mono big (by decide : 3 ≤ 4))
  apply le_trans _ (order_spend big c₁ k q r)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [map_sub,focus_rotate]
  have d := tail_card j
  have under : Fintype.card {l // l ≠ j} ≤ q := by omega
  have place : InPlace b (tails j D) s U (focusAt b c j X) ε := by
    intro W hW
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact fix W hW
  apply (order_branch b (tails j D) a step v under (by omega) prev
    (by rwa [LinearIsometryEquiv.norm_map]) place ep r cost).trans
  refine mul_le_mul_of_nonneg_right ?_ (order_positive _ _ _).le
  rw [slotCost,slotCost,Fintype.card_prod,Fintype.card_prod]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ d.le)) (by norm_num))

theorem order_move (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 22825000)⁻¹)
    (v : Admissible Q J K V) (qmax : q ≤ t^13350000) :
    OrderMove b s U V t μ q := by
  induction q with
  | zero => exact order_zero b v
  | succ _ ih => exact order_step b a step v qmax (ih (by omega))

end Front
end BGT.Gap.Power.Rotations
