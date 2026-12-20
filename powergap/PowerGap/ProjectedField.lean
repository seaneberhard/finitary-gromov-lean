/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ResidualCut

/-! Uniform control of the projected field at all Gaussian inputs. The commutator error is used just at the letters. -/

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

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem transverse_move [Nontrivial F] (ν : Law F) (lp : 1 ≤ L) (p : ‖x‖ ≤ 1)
    (M : F ⊗[ℝ] F) (g h : F) :
    ‖transverse ν L x M g-transverse ν L x M h‖ ≤ 12*L*‖g-h‖ := by
  have d : 1 ≤ √(dR F) := Real.one_le_sqrt.mpr dR_one
  have y := zero_lt_one.trans_le d
  have z := (le_mul_of_one_le_left (norm_nonneg _) d).trans (radial_move y g h)
  refine (away_move (radial_small y g) (radial_small y h)
    (response_le ν L M (reward L h) p) (fieldAt ν L x M g)).trans ?_
  have c := field_move ν (zero_lt_one.trans_le lp) p M g h
  change ‖fieldAt ν L x M g-fieldAt ν L x M h‖ + 2*_ ≤ _
  linarith only [c,z,le_mul_of_one_le_left (norm_nonneg (g-h)) lp]

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem projected_rot (p : ‖f g‖ ≤ 1) (c : commError T.starProjection V ≤ a)
    (b : ‖V (f g)-f (V g)‖ ≤ r) :
    ‖V (projected Tᗮ f g)-projected Tᗮ f (V g)‖ ≤ a+r := by
  have d : ‖Tᗮ.starProjection * op V-op V*Tᗮ.starProjection‖ ≤ a := by
    rw [opposite,norm_sub_rev]
    exact c
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Tᗮ.starProjection (V (f g))) _).trans
    (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) p).trans d)
  · rw [projected,← map_sub]
    exact (Tᗮ.norm_starProjection_apply_le _).trans b

structure SmoothField (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (f : F → F) : Prop where
  cont : Continuous f
  bound : ∀ g, ‖f g‖ ≤ 1
  move : ∀ g h, ‖f g-f h‖ ≤ 12*power t 910000*‖g-h‖
  rot : ∀ V ∈ P, ∀ g, ‖V (f g)-f (V g)‖ ≤ slack big k 104

theorem MedianCut.smooth [Nontrivial F] (law : WeakLaw big k P ν)
    (p : ‖x‖ ≤ 1) (fix : correction e ν (temp t) M = M)
    (a : MedianCut big k P (transverse ν (temp t) x M) T) :
    SmoothField big k P (projected Tᗮ (transverse ν (temp t) x M)) := by
  have b := transverse_le ν (temp t) p M
  refine ⟨projected_cont _ (transverse_cont ν (temp_pos big) p M),
    projected_le _ b,fun g h => ?_,fun V hv g => ?_⟩
  · rw [projected,projected,← map_sub]
    refine (Tᗮ.norm_starProjection_apply_le _).trans
      ((transverse_move ν (temp_one big) p M g h).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (power_mono big (by decide : 900000 ≤ 910000)) (by norm_num))
      (norm_nonneg _)
  · refine (projected_rot (b g) (a.stable _ hv) (law.transverse_rot p fix g hv)).trans ?_
    have l : 2 ≤ tower t 103 := le_trans (by norm_num) (tower_big big _ (by decide))
    linarith only [slack_grows big k (by decide : 103 < 104) l,
      slack_mono big k (by decide : 101 ≤ 103)]

end Sketch
end BGT.Gap.Power.Rotations
