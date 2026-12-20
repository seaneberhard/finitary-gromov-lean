/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.UtilityWeight

/-! The two tilted moments commute approximately with the rotation letters when the penalty is rotated along with the input. -/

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

variable [FiniteDimensional ℝ F]

omit [DecidableEq (Rot F)] in
theorem utility_rot (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) (V U : Rot F) :
    utility L x (reward L (V g)) (adRot V M) (V*U) =
      utility L x (reward L g) M U := by
  change L*(⟪V (U x),reward L (V g)⟫-⟪dyad (V (U x)),adRot V M⟫) = _
  rw [reward_rot,V.inner_map_map,dyad_rot,(adRot V).inner_map_map]
  rfl

omit [DecidableEq (Rot F)] [FiniteDimensional ℝ F] in
theorem tilted_observable (ν : Law F) (V : Rot F) (A : Rot E) (W : Rot F → ℝ)
    (f : Rot F → E) (comm : ∀ U, f (V*U) = A (f U)) :
    ν.tilt W (Rotations.shift V f) = A (ν.tilt W f) := by
  simp only [Law.tilt,Law.mean,Rotations.shift,comm,map_smul,map_sum]

theorem slack_delta (big : 6000001 ≤ t) (k : ℕ) : 2*(weak big).δ k ≤ slack big k 100 := by
  rw [slack,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_trans (by norm_num) (tower_big big 100 (by decide))) (weak_delta big k).le

theorem WeakLaw.transfer (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (g : F) (v : V ∈ P) (A : Rot E) (f : Rot F → E) (comm : ∀ U, f (V*U) = A (f U))
    (n : ∀ U, ‖f U‖ ≤ 1)
    (step : ∀ U Y, ‖op U-op Y‖ ≤ (weak big).δ k → ‖f U-f Y‖ ≤ 2*(weak big).δ k) :
    ‖A ((posterior ν (temp t) x (reward (temp t) g) M).mean f)-
      (posterior ν (temp t) x (reward (temp t) (V g)) (adRot V M)).mean f‖ ≤
      68*slack big k 100 := by
  have w := a.weight p (((adRot V).norm_map _).le.trans b) (V g)
  have h := w.tilt_shift a.compares (slack_pos _ _ _).le
    (weak_tiny _ _ a.index (by decide)) v (a.symmetric V v) f n
    (fun U Y e => (step U Y e).trans (slack_delta big k))
  unfold posterior
  rw [gibbs_mean,gibbs_mean,← tilted_observable ν V A _ f comm]
  have y : Rotations.shift V (fun U => exp (utility (temp t) x
      (reward (temp t) (V g)) (adRot V M) U)) =
      (fun U => exp (utility (temp t) x (reward (temp t) g) M U)) := by
    funext U
    rw [Rotations.shift,utility_rot]
  rw [y] at h
  exact h

theorem WeakLaw.field_shift (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (g : F) (v : V ∈ P) :
    ‖V (fieldAt ν (temp t) x M g)-fieldAt ν (temp t) x (adRot V M) (V g)‖ ≤
      68*slack big k 100 :=
  a.transfer p b g v V (fun U => U x) (fun _ => rfl) (fun U => (U.norm_map _).le.trans p)
    (fun _ _ e => (image_close p e).trans (le_mul_of_one_le_left (weak_delta big k).le
      (by norm_num)))

theorem WeakLaw.matrix_shift (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (g : F) (v : V ∈ P) :
    ‖adRot V (matrixAt ν (temp t) x M g)-matrixAt ν (temp t) x (adRot V M) (V g)‖ ≤
      68*slack big k 100 :=
  a.transfer p b g v (adRot V) (fun U => dyad (U x)) (fun U => dyad_rot V (U x))
    (fun U => dyad_le ((U.norm_map _).le.trans p)) (fun _ _ e => dyad_close p e)

end Sketch
end BGT.Gap.Power.Rotations
