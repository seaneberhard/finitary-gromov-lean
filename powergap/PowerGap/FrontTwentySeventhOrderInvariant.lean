/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhFullRemoval

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathBudget.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Allow a fixed number of repetitions on each path of the tensor expansion. Lowering the order does not reset the allowance. -/

section
open Filter
open scoped BigOperators
open Sketch

set_option exponentiation.threshold 400000000
variable {t q n m r : ℕ} {ε : ℝ}

def orderLoss (t q r : ℕ) : ℝ :=
  (tower t 5)^q*((tower t 26263770)⁻¹+(5/6)^r)

theorem order_min (t q r : ℕ) : (tower t 26263770)⁻¹ ≤ orderLoss t q r :=
  (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) r)).trans
    (le_mul_of_one_le_left (add_nonneg (inv_nonneg.mpr (tower_pos _ _).le)
      (pow_nonneg (by norm_num) r)) (one_le_pow₀ (tower_one _ _)))

theorem order_positive (t q r : ℕ) : 0 < orderLoss t q r :=
  (inv_pos.mpr (tower_pos _ _)).trans_le (order_min _ _ _)

theorem order_recur (t q r : ℕ) :
    (5/6:ℝ)*orderLoss t q r ≤ orderLoss t q (r+1) := by
  rw [orderLoss,orderLoss,mul_left_comm,pow_succ' (5/6:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (tower_pos _ _).le _)
  linarith only [inv_pos.mpr (tower_pos t 26263770)]

theorem order_pay (t q r m : ℕ) :
    2*(tower t 26263770)⁻¹+(m:ℝ)*(6*orderLoss t q (r+1))+
      2/3*(slotCost m*orderLoss t q r) ≤ slotCost m*orderLoss t q (r+1) := by
  have u : 0 ≤ slotCost m := by unfold slotCost; positivity
  have a := mul_le_mul_of_nonneg_left (order_recur t q r) u
  unfold slotCost at a ⊢
  linarith only [a,order_min t q (r+1),order_positive t q (r+1),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (order_positive t q (r+1)).le]

theorem order_start (t q m : ℕ) : 2 ≤ slotCost m*orderLoss t q 0 := by
  have a : 1 ≤ orderLoss t q 0 := by
    rw [orderLoss,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (tower_one _ _))
      (le_add_of_nonneg_left (inv_nonneg.mpr (tower_pos _ _).le))
  have k : 2 ≤ slotCost m := by unfold slotCost; linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact k.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans k) a)

theorem order_spend (big : 6000001 ≤ t) (dn : (n:ℝ) ≤ tower t 4)
    (dm : (m:ℝ) ≤ tower t 4) (q r : ℕ) :
    n*(slotCost m*orderLoss t q r) ≤ orderLoss t (q+1) r := by
  have b : 1 ≤ tower t 4 := tower_one _ _
  have w : 52 ≤ tower t 4 := (by norm_num : (52:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have f : slotCost m ≤ (tower t 4)^2 := by
    unfold slotCost
    nlinarith only [dm,b,w]
  have k := (mul_le_mul dn f (show 0 ≤ slotCost m by unfold slotCost; positivity)
    (tower_pos _ _).le).trans ((pow_succ' _ 2).symm.le.trans
      (tower_raise big (by decide : 4 < 5) (by omega)))
  rw [← mul_assoc,show orderLoss t (q+1) r = tower t 5*orderLoss t q r by
    simp only [orderLoss,pow_succ',mul_assoc]]
  exact mul_le_mul_of_nonneg_right k (order_positive _ _ _).le

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathEstimate.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Uniform control with a remaining allowance of repetitions shared by all lower tensor orders. -/

section
open Filter
open scoped BigOperators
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

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PairBranch.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! One projection creates lower-order pieces and a remainder of norm at most two thirds. Only the remainder needs more precision. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 400000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_parts (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 26263770)⁻¹)
    (ord : Fintype.card I ≤ t^12992000)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ μ) :
    ∃ (X : Pieces I D J K) (W : E ⊗[ℝ] F),
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X-W)‖ ≤ (tower t 26263770)⁻¹ ∧
      ‖W‖ ≤ 2/3 ∧ InPlace b c s U W (tower t 5*ε/4) ∧
      ∀ q, ‖X q‖ ≤ 6 ∧ ∀ V ∈ relatives s U,
        ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ 2*ε := by
  have pos := (Nat.zero_le _).trans_lt a.high
  have small := (a.insertion_cost ord).1
  obtain ⟨H,W,⟨X,rfl⟩,bound,move,smallW,fixedW,error⟩ := step ord c norm fix p cost
  refine ⟨X,W,error,smallW,fixedW,fun q => ⟨?_,?_⟩⟩
  · exact (part_norm b c a.units X pos small q).trans (by linarith)
  intro V hV
  have d := part_norm b c a.units (X-rotatedParts b V X) pos small q
  rw [map_sub,← assembly_rotate b c (central_rel a.left hV) (central_rel a.right hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.BranchMotion.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Motion of the remainder is measured at the same distinguished slot. The number of slots is paid only when the order drops. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 400000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

variable {V : Rot E} {q : ℕ}

theorem order_branch (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 26263770)⁻¹)
    (v : Admissible Q J K V) (ord : Fintype.card I ≤ q) (size : q ≤ t^12992000)
    (prev : OrderMove b s U V t μ q) (n : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε)
    (p : 0 ≤ ε) (r : ℕ)
    (cost : (tower t 5)^r*ε ≤ μ) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤
      slotCost (Fintype.card (I × UnitIndex J K))*orderLoss t q r := by
  induction r generalizing T ε with
  | zero =>
    have f := norm_sub_le T (rotateFirst b c V T)
    rw [LinearIsometryEquiv.norm_map] at f
    exact (first_contract _ _).trans (f.trans ((by linarith only [n] : ‖T‖+‖T‖ ≤ 2).trans
      (order_start _ _ _)))
  | succ r ih =>
    have ep := mul_nonneg (tower_pos t 5).le p
    have y := cost
    rw [pow_succ,mul_assoc] at y
    have le := le_mul_of_one_le_left ep (one_le_pow₀ (tower_one t 5) (n := r))
    obtain ⟨X,W,e,m,f,z⟩ := order_parts b c a step (ord.trans size) n fix p (le.trans y)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [m]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (tower t 5*ε) := by
      intro R hR
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [f R hR,ep]
    have tail := ih wn wf ep y
    have step := assembly_motion b c v.left v.right X
      (r := 6*orderLoss t q (r+1)) (fun j => prev.six b _ ((tail_card j.1).le.trans ord)
        _ _ (z j).1 p cost (z j).2)
    exact (branch_motion b c v.fix e step tail).trans (order_pay _ _ _ _)

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathMotion.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! Induct on tensor order. Each call passes its remaining precision allowance to every lower-order coefficient. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_step (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t μ (tower t 26263770)⁻¹)
    (v : Admissible Q J K V) (qmax : q+1 ≤ t^12992000)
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
    (by decide : (12992000:ℕ) ≤ 71300000)))).trans (tower_mono big (by decide : 3 ≤ 4))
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
    (step : ReductionAt b s U J K Q t μ (tower t 26263770)⁻¹)
    (v : Admissible Q J K V) (qmax : q ≤ t^12992000) :
    OrderMove b s U V t μ q := by
  induction q with
  | zero => exact order_zero b v
  | succ _ ih => exact order_step b a step v qmax (ih (by omega))

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathTransfer.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_cycles (big : 6000001 ≤ t) :
    (tower t 5)^(4*t^26263770) ≤ tower t 26268770 := by
  have d : 4*t^26263770 ≤ t^26263771 := by
    rw [pow_succ' t 26263770]
    exact Nat.mul_le_mul_right _ (by omega)
  exact tensor_power big d (by decide)

theorem order_exact (big : 6000001 ≤ t) (dim : q ≤ t^12992000) :
    orderLoss t q (4*t^26263770) ≤ (tower t 26258770)⁻¹ := by
  have a : (5/6:ℝ)^(4*t^26263770) ≤ (tower t 26263770)⁻¹ := by
    rw [tower,pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have f := tensor_power (a := 5) (c := 26258770) big dim (by decide)
  have w : 2 ≤ tower t 26258770 := le_trans (by norm_num) (tower_big big _ (by decide))
  rw [orderLoss]
  refine (mul_le_mul f (add_le_add le_rfl a) (by have := tower_pos t 26263770; positivity)
    (tower_pos _ _).le).trans ?_
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (tower_pos _ _).le)
    (tower_pos _ _).le).trans (by rw [← sq,← pow_succ]; exact tower_raise big (by decide) (by omega))

end

/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathTransfer.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

section
open Filter
open scoped BigOperators
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_invariant (a : FieldData t p s U J K η)
    (step : ReductionAt b s U J K Q t (clockAt t η 6) (tower t 26263770)⁻¹)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ t^12992000)
    (X : F) (n : ‖X‖ ≤ 1)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ clockAt t η 5)
    (v : Admissible Q J K V) :
    ‖X - liftRot b c V X‖ ≤ (tower t 26258770)⁻¹ := by
  have l := a.big
  have big : 6000001 ≤ t := by omega
  have ep := (a.positive 5).le
  have cost : (tower t 5)^(4*t^26263770)*clockAt t η 5 ≤ clockAt t η 6 := by
    rw [show (6:ℕ)=5+1 by decide,clock_add,pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (order_cycles big) ep
  exact (order_move b a step v ord c le_rfl _ X n _ ep cost fix).trans (order_exact big ord)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
