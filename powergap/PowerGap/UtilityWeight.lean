/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Temperature

/-! Uniform bounds on the reward and the operator Lipschitz constant, with the additive cost of each exponential tilt. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

omit [DecidableEq (Rot F)] in
theorem utility_abs (lp : 0 < L) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ L) (g : F) (U : Rot F) :
    |utility L x (reward L g) M U| ≤ 2*L^2 := by
  have u := (U.norm_map _).le.trans p
  have a : |⟪U x,reward L g⟫| ≤ L := by
    rw [real_inner_comm]
    exact (inner_estimate _ u).trans (reward_norm lp g)
  have r := (abs_sub _ _).trans (add_le_add a ((dyad_test u M).trans b))
  rw [utility,abs_mul,abs_of_pos lp]
  exact (mul_le_mul_of_nonneg_left r lp.le).trans_eq (by ring)

omit [DecidableEq (Rot F)] in
theorem image_close (p : ‖x‖ ≤ 1) (l : ‖op U-op V‖ ≤ δ) : ‖U x-V x‖ ≤ δ :=
  ((op U-op V).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) p).trans l)

omit [DecidableEq (Rot F)] in
theorem dyad_close (p : ‖x‖ ≤ 1) (l : ‖op U-op V‖ ≤ δ) :
    ‖dyad (U x)-dyad (V x)‖ ≤ 2*δ :=
  (dyad_sub ((U.norm_map _).le.trans p) ((V.norm_map _).le.trans p)).trans
    (mul_le_mul_of_nonneg_left (image_close p l) (by norm_num))

omit [DecidableEq (Rot F)] in
theorem utility_move (lp : 0 < L) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ L) (g : F)
    (l : ‖op U-op V‖ ≤ δ) :
    utility L x (reward L g) M U-utility L x (reward L g) M V ≤ 3*L^2*δ := by
  have a := (norm_inner_le_norm (𝕜 := ℝ) (U x-V x) (reward L g)).trans
    (mul_le_mul (image_close p l) (reward_norm lp g) (norm_nonneg _) ((norm_nonneg _).trans l))
  have c := (norm_inner_le_norm (𝕜 := ℝ) (dyad (U x)-dyad (V x)) M).trans
    (mul_le_mul (dyad_close p l) b (norm_nonneg _)
      ((norm_nonneg _).trans (dyad_close p l)))
  rw [Real.norm_eq_abs,inner_sub_left] at a c
  unfold utility
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp a).2 lp.le,
    mul_le_mul_of_nonneg_left (abs_le.mp c).1 lp.le]

theorem WeakLaw.weight (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t) (g : F) :
    TiltBound (fun V => exp (utility (temp t) x (reward (temp t) g) M V))
      ((weak big).δ k) (slack big k 100) (dust big k)
      (exp (-(2*temp t^2))) (exp (2*temp t^2)) := by
  have r := temp_pos big
  refine ⟨exp_pos _,fun U => exp_le_exp.mpr (abs_le.mp (utility_abs r p b g U)).1,
    fun U => exp_le_exp.mpr (abs_le.mp (utility_abs r p b g U)).2,?_,temp_dust big k⟩
  intro U V d
  exact exp_tiny (slack_pos _ _ _).le (weak_tiny _ _ a.index (by decide))
    ((utility_move r p b g d).trans (temp_change _ _))

end Sketch
end BGT.Gap.Power.Rotations
