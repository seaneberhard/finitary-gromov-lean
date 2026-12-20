/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenRow
public import PowerGap.ConjugateMoments

/-! Convert the projected error estimate to the usual scalar traces on each controlled prefix. -/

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

variable {δ : ℝ}

theorem screened_coordinate (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε)
    (ep : 0 ≤ ε) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X)
    (cy : Commute J (spun Z U)) (v : GoodTrace L η (screen P (units4 J K)) X Z U)
    (cost : (L:ℝ)*ε ≤ 1) (sum : η+96*((L:ℝ)*ε) ≤ δ)
    (hm : m ≤ L) (hk : k < L)
    (h : k ≤ 1 ∨ TightRows (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) m k)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) :
    ∑ j ∈ range (k+1), |coordinateError (units4 J K) X Z U m w j| ≤ δ*2^m := by
  have y := spun_small z U
  have a := moments_bound s x y
  have b := moments_bound s y x
  have row := h.elim (small_rows a b m) id
  have gr (j : ℕ) (hj : j ≤ k) : (↑(j+1:ℕ):ℝ)*ε ≤ L*ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ep
  have aux (j : ℕ) (hj : j ∈ range (k+1)) :
      |coordinateError (units4 J K) X Z U m w j| ≤
        |coordinateError (screen P (units4 J K)) X Z U m w j| + 96*ε*2^m := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have l := (screen_loop s p t ep x y cx cy lo m j).trans
      (mul_le_mul_of_nonneg_left (screen_row a b row hj' ((gr _ hj').trans cost))
        (by positivity : (0:ℝ) ≤ 8*ε))
    have c := abs_sub_abs_le_abs_sub (coordinateError (units4 J K) X Z U m w j)
      (coordinateError (screen P (units4 J K)) X Z U m w j)
    exact sub_le_iff_le_add'.mp ((c.trans l).trans_eq (by ring))
  refine (sum_le_sum aux).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  refine (add_le_add (v.partial hm w hk) le_rfl).trans ?_
  have f := (add_le_add_right (mul_le_mul_of_nonneg_left (gr k le_rfl)
    (by norm_num : (0:ℝ) ≤ 96)) η).trans sum
  linarith only [mul_le_mul_of_nonneg_right f (show 0 ≤ (2:ℝ)^m by positivity)]

theorem screened_meets (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε)
    (ep : 0 ≤ ε) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X)
    (cy : Commute J (spun Z U)) (v : GoodTrace L η (screen P (units4 J K)) X Z U)
    (cost : (L:ℝ)*ε ≤ 1) (sum : η+96*((L:ℝ)*ε) ≤ δ) :
    StepMeets L (2*δ) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  intro m a k hk h
  rw [two_mul,add_mul]
  refine le_trans ?_ (add_le_add
    (screened_coordinate s p t ep x z cx cy v cost sum a hk h (Or.inl rfl : (0:Fin 4) = 0 ∨ (0:Fin 4) = 1))
    (screened_coordinate s p t ep x z cx cy v cost sum a hk h (Or.inr rfl : (1:Fin 4) = 0 ∨ (1:Fin 4) = 1)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← loop_equation s cx cy]
  simp only [coordinateError,units4,Matrix.cons_val_zero,Matrix.cons_val_one,adj_id,one_mul]
  exact Complex.norm_le_abs_re_add_abs_im _

end Sketch
end BGT.Gap.Power.Rotations
