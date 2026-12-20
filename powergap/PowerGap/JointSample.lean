/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankAllowance

/-! A single sampled word with all the small errors, including the swapped equations for its inverse. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def GoodTrace (L : ℕ) (ε : ℝ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) : Prop :=
  ∀ m ≤ L, ∀ i, ∑ k ∈ range L, |coordinateError R X Z U m i k| ≤ ε*2^m

omit [FiniteDimensional ℝ E] in
theorem sum_abs_square (f : ℕ → ℝ) (L : ℕ) :
    (∑ k ∈ range L, |f k|)^2 ≤ (∑ k ∈ range L, (f k)^2) * (L:ℝ) := by
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq (range L) (fun k => |f k|) (fun _ => (1:ℝ))

theorem good_of_square (e : 0 ≤ ε) (a : sumErrors L R X Z U * (L:ℝ) ≤ ε^2) :
    GoodTrace L ε R X Z U := by
  intro m hm i
  have l : rowWeight m * (∑ k ∈ range L, (coordinateError R X Z U m i k)^2) ≤ sumErrors L R X Z U := by
    refine le_trans ?_ (single_le_sum
      (fun j _ => mul_nonneg (rowWeight_pos j).le
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
      (mem_range.mpr (Nat.lt_succ_of_le hm)))
    apply mul_le_mul_of_nonneg_left _ (rowWeight_pos m).le
    exact single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  exact le_of_sq_le_sq ((sum_abs_square _ _).trans
    (rowWeight_extract l (Nat.cast_nonneg L) a)) (by positivity)

theorem GoodTrace.partial (v : GoodTrace L ε R X Z U) (n : m ≤ L) (i : Fin 4) (p : k ≤ L) :
    ∑ j ∈ range k, |coordinateError R X Z U m i j| ≤ ε*2^m :=
  (sum_le_sum_of_subset_of_nonneg (range_mono p) (fun _ _ _ => abs_nonneg _)).trans (v m n i)

theorem read_errors {h l : ℕ} (big : 6000001 ≤ t) (b : scaledErrors t h l R X Z U ≤ 1) :
    GoodTrace (t^h) (power t l)⁻¹ R X Z U ∧ GoodTrace (t^h) (power t l)⁻¹ R Z X U⁻¹ := by
  have e := inv_nonneg.mpr (power_pos big l).le
  have v := read_price (s := l) (L := t^h) (u := bothErrors (t^h) R X Z U) big b
  refine ⟨good_of_square e (le_trans ?_ v),good_of_square e (le_trans ?_ v)⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sumErrors_nonneg _ _ _ _ _))
      (power_pos big _).le
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sumErrors_nonneg _ _ _ _ _))
    (power_pos big _).le

variable [Nontrivial E]

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {s : Finset A} {T : A → Rot E}

theorem Design.linear (a : Ready big i h s T J K) (d : Design law Q q t i h s T J K)
    (z : ‖Z‖ ≤ 1) (p : adjoint Z = Z) (y : ‖B‖ ≤ 1) :
    |law.mean (fun U => tau (B*spun Z U)) - tau B * tau Z| ≤ 64*(dR Q+1)*(dR E)⁻¹ :=
  symmetric_average big a.dim d.moments a.units z p y

end Sketch
end BGT.Gap.Power.Rotations
