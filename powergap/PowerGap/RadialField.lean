/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectedField
public import PowerGap.CappedLoss

/-! Radial truncation of the transverse field and quantitative control of its modulus of continuity and its covariance. -/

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

def boosted (t : ℕ) (f : F → F) (g : F) := radial (invPower t 6440) (f g)

theorem boost_cont (big : 6000001 ≤ t) (c : Continuous f) : Continuous (boosted t f) :=
  (radial_cont (invPower_pos big _)).comp c

theorem boost_le (big : 6000001 ≤ t) (f : F → F) (g : F) : ‖boosted t f g‖ ≤ 1 :=
  radial_small (invPower_pos big _) _

omit [InnerProductSpace ℝ F] in
theorem boost_scale (big : 6000001 ≤ t) (x : F) :
    (max (invPower t 6440) ‖x‖)⁻¹ ≤ power t 6440 := by
  refine ((inv_le_inv₀ (radial_pos (invPower_pos big _) x) (invPower_pos big _)).mpr
    (le_max_left _ _)).trans_eq ?_
  rw [invPower,inv_inv]

theorem boost_axis (big : 6000001 ≤ t) (f : F → F) (g z : F) :
    ⟪boosted t f g,z⟫^2 ≤ power t 12880*⟪f g,z⟫^2 := by
  rw [boosted,radial,real_inner_smul_left,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (inv_pos.mpr (radial_pos (invPower_pos big _) _)).le
    (boost_scale big _) 2).trans_eq (by rw [sq,power_mul])

theorem boost_move (big : 6000001 ≤ t) (g h : F) :
    2*‖radial (invPower t 6440) g-radial (invPower t 6440) h‖ ≤ power t 6441*‖g-h‖ := by
  have a := radial_move (invPower_pos big 6440) g h
  rw [invPower,inv_mul_le_iff₀ (power_pos big _)] at a
  refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have p := mul_le_mul_of_nonneg_right (power_gain big (by decide : 6440 < 6441)
    (by norm_num : (4:ℝ) ≤ 6000001)) (norm_nonneg (g-h))
  linarith only [p]

variable [Nontrivial F] [FiniteDimensional ℝ F]

theorem boost_transverse_move (big : 6000001 ≤ t) (ν : Law F) (p : ‖x‖ ≤ 1)
    (M : F ⊗[ℝ] F) (g h : F) :
    ‖boosted t (transverse ν (temp t) x M) g-boosted t (transverse ν (temp t) x M) h‖ ≤
      12*power t 910000*‖g-h‖ := by
  have a := transverse_move ν (temp_one big) p M g h
  refine (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
    ((boost_move big _ _).trans
      ((mul_le_mul_of_nonneg_left a (power_pos big _).le).trans ?_))
  rw [← mul_assoc,mul_left_comm (power t 6441) 12,temp,power_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)) (norm_nonneg _)

variable [DecidableEq (Rot F)]
  [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

theorem WeakLaw.boost_rot (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) (g : F) (v : V ∈ P) :
    ‖V (boosted t (transverse ν (temp t) x M) g)-
      boosted t (transverse ν (temp t) x M) (V g)‖ ≤ slack big k 102/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,boosted,boosted,← radial_rot]
  refine (boost_move big _ _).trans ((mul_le_mul_of_nonneg_left (a.transverse_rot p fix g v)
    (power_pos big _).le).trans ?_)
  exact slack_grows big k (by decide) (polynomial_le_tower big (by decide) _ (by decide))

theorem WeakLaw.fixed_boost (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    Fixed P id (mat (moment (boosted t (transverse ν (temp t) x M)))) (slack big k 102) := by
  intro V v
  exact (moment_fixed (boost_cont big (transverse_cont ν (temp_pos big) p M))
    (boost_le big _) (fun g => a.boost_rot p fix g v)).trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
