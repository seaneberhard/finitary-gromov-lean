/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalRecursion
public import PowerGap.MixedProduct

/-! Use the first two equations unconditionally. Longer traces only need the induction hypotheses. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

variable [Nontrivial E]

theorem small_mix {A : MomentGrid} (a : SmallStart A) (b : Bool) : MixedStart A b := by
  refine ⟨a.1,fun m => (a.2 m).trans ?_⟩
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedHead,headAllowance]
  | _+2 => exact le_rfl

theorem local_commutator_tail (s : ScalarList J K) (u : Commute J (op U)) (e : ε ≤ 1/1000)
    (p : StepMeets L ε (startGrid J V U) (endGrid J V U))
    (r : StepMeets L ε (endGrid J V U) (startGrid J V U)) (v : TwoTraces J V) :
    ShortTail L J ⁅V,U⁆ := by
  have a : SmallStart (startGrid J V U) := by
    apply both_start (start_init s _ _) _ _ (fun m => start_bound s _ _ m 0)
    · rw [start_col,traces_first]; exact v.1
    rw [start_col]; exact v.2
  have b : SmallStart (endGrid J V U) := by
    apply both_start (end_init s _ _) _ _ (fun m => end_bound s _ _ m 0)
    · rw [end_col_norm s u,traces_first]; exact v.1
    rw [end_col_norm s u]; exact v.2
  simpa only [ShortTail,start_row] using local_summable p r e (small_mix a true) (small_mix b false)

theorem local_commutator_step (s : ScalarList J K) (u : Commute J (op U)) (l : 2 ≤ L)
    (e : ε ≤ 1/1000) (p : StepMeets L ε (startGrid J V U) (endGrid J V U))
    (r : StepMeets L ε (endGrid J V U) (startGrid J V U)) :
    SquaresBias L ε J V ⁅V,U⁆ := by
  have h := commutator_first s u (by decide : 1 ≤ 2) (p.early l)
  refine ⟨h,?_,fun v => (local_commutator_tail s u e p r v).light⟩
  intro v
  have a := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  have b : ‖ctau J (op ⁅V,U⁆)‖ ≤ 2/100 := by
    have n : 0 ≤ bias J V := norm_nonneg _
    nlinarith
  refine ⟨b,?_⟩
  rw [← start_row]
  apply (p.early l).second (start_init s _ _) le_rfl e _ _ _ (start_bound s _ _ _ _) (end_bound s _ _ _ _)
  · rw [start_col,traces_first]; exact v
  · rw [end_col_norm s u,traces_first]; exact v
  rw [start_row,traces_first]; exact b

theorem local_mixed_product (s : ScalarList J K) (c : Commute J (op U)) (l : 2 ≤ L)
    (e : ε ≤ 1/1000) (p : StepMeets L ε (mixGrid J V W U) (flipGrid J V W U))
    (r : StepMeets L ε (flipGrid J V W U) (mixGrid J V W U))
    (v : bias J V ≤ 1/100) (w : TwoTraces J W) :
    ‖ctau J (op (V*U*W*U⁻¹)) - ctau J (op W) * ctau J (op V)‖ ≤ ε ∧
      ShortTail L J (V*U*W*U⁻¹) := by
  have a := mix_start s v W U
  have b := flip_start s c w V
  constructor
  · have h := (p.early l).first a.1 (by decide)
    rw [mix_row,traces_first,flip_col s c,traces_first,mixGrid,moments_base,pow_one] at h
    exact h
  simpa only [ShortTail,mix_row] using local_summable p r e a b

end Sketch
end BGT.Gap.Power.Rotations
