/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedEntries
public import PowerGap.WeightedQuadratic

/-! The rank-one field of every remaining witness has small second Gaussian degree. This is the quantitative input for correlated sampling. -/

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

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

variable [Nontrivial F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F}

theorem dim_discount (big : 6000001 ≤ t) {d : ℝ} (a : power t 293598 ≤ d) :
    4/d ≤ invPower t 25836 := by
  rw [invPower,← one_div,div_le_div_iff₀ ((power_pos big _).trans_le a)
    (power_pos big _),one_mul]
  exact (power_gain big (by decide) (by norm_num)).trans a

theorem absorb_second (big : 6000001 ≤ t) {z c y : ℝ} (zp : 0 ≤ z) (yp : 0 ≤ y)
    (m : c ≤ 10*invPower t 25836)
    (b : z ≤ 2*invPower t 8501*y+(2*((invPower t 8501)^3)⁻¹*3)*(c*z)) :
    z ≤ invPower t 8500*y := by
  have p := power_pos big (8501*3)
  rw [show ((invPower t 8501)^3)⁻¹ = power t (8501*3) by rw [invPower_pow,invPower,inv_inv],
    ← mul_assoc _ c] at b
  have d : 2*power t (8501*3)*3*c ≤ 1/2 := by
    have x := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*power t (8501*3)*3)
    have y := (power_inv_gain big (by decide : 8501*3+0 < 25836)
      (by norm_num : (120:ℝ) ≤ 6000001)).trans (invPower_one big _)
    linarith only [x,y]
  linarith only [mul_le_mul_of_nonneg_right d zp,b,mul_le_mul_of_nonneg_right (invPower_gain big (by decide : 8500 < 8501)
    (by norm_num : (4:ℝ) ≤ 6000001)) yp]

theorem Selected.degree_two (s : Selected big k u B ν x M T) (e : OrthonormalBasis I ℝ F) :
    arraySq (dyadArray e (kept ν t x M T)) ≤ invPower t 8500*meanSq (kept ν t x M T) := by
  let f := kept ν t x M T
  have h (z : F) : (∑ i, ‖bundle e f i z‖^2) ≤ 2*(4/dR F)*‖z‖^2 := by
    rw [mul_assoc]
    exact (singleton_le e s.smooth.cont s.smooth.bound z).trans
      (mul_le_mul_of_nonneg_left (s.axis z).1 (by norm_num))
  have p := weighted_criterion e s.smooth.cont s.smooth.bound (invPower_pos big 8501) h
    (row_bound e s.smooth.cont s.smooth.bound)
  refine absorb_second big (arraySq_nonneg _) ((invPower_pos big _).trans s.energy).le ?_ p
  have a : ‖mat (mixed (kept ν t x M T))‖^2 ≤ invPower t 25836 := by
    have v := pow_le_pow_left₀ (norm_nonneg _) s.mixed_op 2
    rw [invPower_pow] at v
    exact v
  have d : 4/dR F ≤ invPower t 25836 := dim_discount big (Nat.cast_le.mpr s.family.rank)
  linarith only [a,d,s.hs]

end Sketch
end BGT.Gap.Power.Rotations
