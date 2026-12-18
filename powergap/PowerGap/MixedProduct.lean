/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AsymmetricMoment
public import PowerGap.CommutatorStep

/-! Control a product with a conjugate of a second word. Only that second word needs a bound for its second power trace. -/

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

abbrev mixGrid (J : E →L[ℝ] E) (V W U : Rot E) :=
  momentsOf J (op V) (spun (op W) U)

abbrev flipGrid (J : E →L[ℝ] E) (V W U : Rot E) :=
  momentsOf J (spun (op W) U) (op V)

theorem mix_row (J : E →L[ℝ] E) (V W U : Rot E) (m : ℕ) :
    mixGrid J V W U 0 m = traces J (V*U*W*U⁻¹) m := by
  rw [mixGrid,moments_zero,spun,adj_op_inv,traces,map_mul,map_mul,map_mul,
    mul_assoc,mul_assoc,mul_assoc]

theorem flip_col (s : ScalarList J K) (c : Commute J (op U)) (V W : Rot E) (m : ℕ) :
    flipGrid J V W U m 0 = traces J W m := by
  rw [flipGrid,moments_base,← spun_pow,ctau_spin c.eq (scalar_skew (scalar_cases s).1)]
  rfl

variable [Nontrivial E]

theorem mix_start (s : ScalarList J K) (v : bias J V ≤ 1/100) (W U : Rot E) :
    MixedStart (mixGrid J V W U) true := by
  constructor
  · rw [mixGrid,moments_base,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]
  intro m
  rw [mixGrid,moments_base]
  match m with
  | 0 =>
    rw [show 0+1 = 1 by rfl,pow_one]
    exact v.trans (by norm_num [mixedHead])
  | 1 | _+2 => exact ctau_small s (pow_small (norm_op _) _)

theorem flip_start (s : ScalarList J K) (c : Commute J (op U)) (w : TwoTraces J W) (V : Rot E) :
    MixedStart (flipGrid J V W U) false := by
  constructor
  · rw [flip_col s c,traces,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]
  intro m
  rw [flip_col s c]
  match m with
  | 0 =>
    rw [show 0+1 = 1 by rfl,traces_first]
    exact w.1
  | 1 => exact w.2
  | _+2 => exact ctau_small s (pow_small (norm_op _) _)

theorem mixed_product (s : ScalarList J K) (c : Commute J (op U)) (l : 1 ≤ L)
    (e : ε ≤ 1/1000) (p : Meets L ε (mixGrid J V W U) (flipGrid J V W U))
    (r : Meets L ε (flipGrid J V W U) (mixGrid J V W U))
    (v : bias J V ≤ 1/100) (w : TwoTraces J W) :
    ‖ctau J (op (V*U*W*U⁻¹)) - ctau J (op W) * ctau J (op V)‖ ≤ ε ∧
      ShortTail L J (V*U*W*U⁻¹) := by
  have a := mix_start s v W U
  have b := flip_start s c w V
  constructor
  · have h := p.first a.1 l
    rw [mix_row,traces_first,flip_col s c,traces_first,mixGrid,moments_base,pow_one] at h
    exact h
  simpa only [ShortTail,mix_row] using asymmetric_summable p r e a b

end Sketch
end BGT.Gap.Power.Rotations
