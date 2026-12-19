/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscEnergy
public import PowerGap.CommutatorGrid

/-! One commutator squares the bias up to a small complex error. Further conclusions hold if the first one or two traces start small. -/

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

def TwoTraces (J : E →L[ℝ] E) (V : Rot E) : Prop :=
  bias J V ≤ 2/100 ∧ ‖traces J V 2‖ ≤ 6/100

def ShortTail (L : ℕ) (J : E →L[ℝ] E) (V : Rot E) : Prop :=
  ∑ k ∈ range L, ‖traces J V (k+1)‖ ≤ 1/100

theorem ShortTail.light (h : ShortTail L J V) : Disc.Light L V := by
  refine (sum_le_sum ?_).trans (show ∑ k ∈ range L, ‖traces J V (k+1)‖ ≤ 1/100 from h)
  intro k _
  have g : |Disc.coeff V k| ≤ 1 := (tau_bound _).trans (norm_op _)
  rw [← sq_abs,sq]
  exact (mul_le_of_le_one_left (abs_nonneg _) g).trans (Disc.coeff_le V J k)

structure SquaresBias (L : ℕ) (ε : ℝ) (J : E →L[ℝ] E) (V W : Rot E) : Prop where
  first : ‖ctau J (op W) - ((bias J V)^2:ℝ)‖ ≤ ε
  second : bias J V ≤ 1/100 → TwoTraces J W
  tail : TwoTraces J V → Disc.Light L W

theorem SquaresBias.upper (p : SquaresBias L ε J V W) :
    bias J W ≤ (bias J V)^2 + ε := by
  have a := (norm_sub_norm_le _ _).trans p.first
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  exact (sub_le_iff_le_add'.mp a)

theorem SquaresBias.real (p : SquaresBias L ε J V W) :
    (bias J V)^2 - ε ≤ tau (op W) := by
  have a := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans p.first)
  rw [Complex.sub_re,Complex.ofReal_re,ctau_re] at a
  linarith

theorem real_le_bias (J : E →L[ℝ] E) (V : Rot E) : tau (op V) ≤ bias J V :=
  (le_abs_self _).trans (Complex.abs_re_le_norm (ctau J (op V)))

theorem SquaresBias.lower (p : SquaresBias L ε J V W) :
    (bias J V)^2 - ε ≤ bias J W := p.real.trans (real_le_bias _ _)

variable [Nontrivial E]

theorem commutator_first (s : ScalarList J K) (u : Commute J (op U)) (l : 1 ≤ L)
    (p : Meets L ε (startGrid J V U) (endGrid J V U)) :
    ‖ctau J (op ⁅V,U⁆) - ((bias J V)^2:ℝ)‖ ≤ ε := by
  have a := p.first (start_init s _ _) l
  rw [start_row,end_col s u,start_col,traces_first,traces_first,mul_comm,
    Complex.mul_conj,← Complex.sq_norm] at a
  exact a

theorem commutator_tail (s : ScalarList J K) (u : Commute J (op U)) (e : ε ≤ 1/1000)
    (p : Meets L ε (startGrid J V U) (endGrid J V U))
    (r : Meets L ε (endGrid J V U) (startGrid J V U)) (v : TwoTraces J V) :
    ShortTail L J ⁅V,U⁆ := by
  have a : SmallStart (startGrid J V U) := by
    apply both_start (start_init s _ _) _ _ (fun m => start_bound s _ _ m 0)
    · rw [start_col,traces_first]; exact v.1
    rw [start_col]; exact v.2
  have b : SmallStart (endGrid J V U) := by
    apply both_start (end_init s _ _) _ _ (fun m => end_bound s _ _ m 0)
    · rw [end_col_norm s u,traces_first]; exact v.1
    rw [end_col_norm s u]; exact v.2
  simpa only [ShortTail,start_row] using moments_summable p r e a b

theorem commutator_step (s : ScalarList J K) (u : Commute J (op U)) (l : 2 ≤ L)
    (e : ε ≤ 1/1000) (p : Meets L ε (startGrid J V U) (endGrid J V U))
    (r : Meets L ε (endGrid J V U) (startGrid J V U)) :
    SquaresBias L ε J V ⁅V,U⁆ := by
  have h := commutator_first s u (by omega : 1 ≤ L) p
  refine ⟨h,?_,fun v => (commutator_tail s u e p r v).light⟩
  intro v
  have a := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  have b : ‖ctau J (op ⁅V,U⁆)‖ ≤ 2/100 := by
    have n : 0 ≤ bias J V := norm_nonneg _
    nlinarith
  refine ⟨b,?_⟩
  rw [← start_row]
  apply p.second (start_init s _ _) l e _ _ _ (start_bound s _ _ _ _) (end_bound s _ _ _ _)
  · rw [start_col,traces_first]; exact v
  · rw [end_col_norm s u,traces_first]; exact v
  rw [start_row,traces_first]; exact b

end Sketch
end BGT.Gap.Power.Rotations
