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

set_option exponentiation.threshold 1200000
variable {t i h : ℕ} {big : 600001 ≤ t}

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
  have m := small_cost a (fun i => ctau J (op (R i))) (le_rfl : (1:ℝ)/10000 ≤ 1/10000)
    (fun i _ => ctau_small s (norm_op (R i)))
  rw [Complex.finrank_real_complex] at m
  exact m

theorem near_scalar_price [Nontrivial E] (big : 600001 ≤ t) (d : finrank ℝ E ≤ t^300000)
    (s : ScalarList J K) (U : Rot E) (e : ∀ x ∈ a, 1-bias J (U⁻¹*R x) ≤ invPower t 50) :
    price a R ((weak big).ρ 0) ≤ 2^(32+40*(t^299955*finrank ℝ E)) := by
  let V := fun x => U⁻¹*R x
  have h := coordinate_price a V s
  have k := factor_cost (T := fun x => deviation J (V x)) (u := a) (r := t^299955)
    (fun x _ => deviation_norm s (V x)) (fun x hx => deviation_trace big d s (e x hx))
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

theorem scalar_price_loss (big : 600001 ≤ t) {d : ℕ} (dim : d ≤ t^300000) :
    t^599970+(32+40*(t^299955*d)) < t^599985 := by
  have p : 1 ≤ t^599970 := Nat.one_le_pow _ _ (by omega)
  have m : t^299955 * d ≤ t^599970 := by
    refine (Nat.mul_le_mul_left _ dim).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have a : 74*t^599970 ≤ t^599971 := by
    rw [show 599971 = 599970+1 by decide,pow_succ' t 599970]
    exact Nat.mul_le_mul_right _ (by omega)
  exact lt_of_lt_of_le (by omega : t^599970+(32+40*(t^299955*d)) < t^599971)
    (Nat.pow_le_pow_right (by omega) (by decide))

end Sketch
end BGT.Gap.Power.Rotations
