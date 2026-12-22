/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NearScalar

/-! A cluster in which all relative elements from one center have trace near the unit circle has small operator-norm diameter cost. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {t i h : ℕ} {big : 6000001 ≤ t}

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {s₀ : Finset I}

theorem deviations_close (s : ScalarList J K) (U V : Rot E)
    (e : ‖ctau J (op U) - ctau J (op V)‖ ≤ 1/10000)
    (g : ‖deviation J U-deviation J V‖ ≤ 1/10000) :
    ‖op U-op V‖ ≤ 2/10000 := by
  have b := (scale_difference (scalar_cases s).1 _ _).trans e
  rw [show op U - op V = (scaleMatrix J (ctau J (op U))-scaleMatrix J (ctau J (op V))) +
    (deviation J U-deviation J V) by unfold deviation; abel]
  exact (norm_add_le _ _).trans ((add_le_add b g).trans_eq (by norm_num))

theorem coordinate_price (a : Finset I) (R : I → Rot E) (s : ScalarList J K) :
    cost a (fun i => ctau J (op (R i))) (1/10000) ≤ 2^32 := by
  have m := Rotations.small_cost a (fun i => ctau J (op (R i))) (le_rfl : (1:ℝ)/10000 ≤ 1/10000)
    (fun i _ => ctau_small s (norm_op (R i)))
  rw [Complex.finrank_real_complex] at m
  exact m

theorem near_scalar_price [Nontrivial E] {u : ℕ} (big : 6000001 ≤ t) (d : finrank ℝ E ≤ t^(1549989+u))
    (s : ScalarList J K) (U : Rot E) (e : ∀ x ∈ a, 1-bias J (U⁻¹*R x) ≤ invPower t u) :
    price a R ((weak big).ρ 0) ≤ 2^(32+40*(t^1549994*finrank ℝ E)) := by
  let V := fun x => U⁻¹*R x
  have h := coordinate_price a V s
  have k := factor_cost (T := fun x => deviation J (V x)) (u := a) (r := t^1549994)
    (fun x _ => deviation_norm s (V x)) (fun x hx => deviation_trace (u := u) big d s (e x hx))
  rw [pow_add]
  refine (joint_cost a (fun x => op (R x)) (fun x => ctau J (op (V x)))
    (fun x => deviation J (V x)) (σ := 1/10000) ?_).trans (Nat.mul_le_mul h k)
  intro i _ j _ c f
  have b := deviations_close s (V i) (V j) c f
  unfold V at b
  rw [map_mul op,map_mul op,← mul_sub,op_left] at b
  refine b.trans ?_
  change 2/10000 ≤ widthAt (t^300000) 3 0
  norm_num [widthAt]

theorem scalar_price_loss (big : 6000001 ≤ t) {d : ℕ} (dp : 0 < d) :
    d*t^1549995+(32+40*(t^1549994*d)) < d*t^1549997 := by
  have tp : 0 < t := by omega
  have one : 1 ≤ d*t^1549995 := Nat.mul_pos dp (pow_pos tp _)
  have small : t^1549994*d ≤ d*t^1549995 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  have a : 74*(d*t^1549995) ≤ d*t^1549996 := by
    rw [mul_left_comm,pow_succ' t 1549995]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  exact lt_of_lt_of_le (by omega : d*t^1549995+(32+40*(t^1549994*d)) < d*t^1549996)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide)))

end Sketch
end BGT.Gap.Power.Rotations
