/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeBudget
public import PowerGap.ProbeClip

/-! A skew probe cannot detect a large component of the uncut transverse field, even though the field may depend on its input. -/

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

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

theorem transverse_skew_small [Nontrivial F] (big : 6000001 ≤ t)
    (dim : finrank ℝ F ≤ t^300000) (ν : Law F) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (sk : adjoint X = -X) (b : ‖X‖ ≤ invPower t 137000) :
    probeSq (transverse ν (temp t) x M) X ≤ invPower t 119998 := by
  have d : dR F ≤ power t 300000 := Nat.cast_le.mpr dim
  have j := response_skew ν (temp_pos big) p M sk (skew_scale big (norm_nonneg _) b)
    ((invPower_tiny big (by decide)).trans_lt (by norm_num))
  rw [transverse_probe_skew ν _ _ _ sk]
  refine (probe_clip ν (temp_pos big) M p (b.trans (invPower_one big _))).trans ?_
  exact (add_le_add (skew_room big d j) (clip_room big (dR_nonneg F) d)).trans
    ((two_mul _).symm.le.trans (invPower_gain big (by decide) (by norm_num)))

theorem transverse_scalar_small [Nontrivial F] (big : 6000001 ≤ t)
    (ν : Law F) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (b : |s| ≤ invPower t 137000) :
    probeSq (transverse ν (temp t) x M) (s • 1) ≤ invPower t 119998 := by
  rw [probe_smul,mul_comm,← sq_abs]
  refine (mul_le_mul (transverse_probe_id ν _ p M)
    (pow_le_pow_left₀ (abs_nonneg _) b _) (sq_nonneg _) (by norm_num)).trans ?_
  rw [invPower_pow]
  exact invPower_gain big (by decide) (by norm_num)

theorem transverse_sum_small [Nontrivial F] (big : 6000001 ≤ t)
    (dim : finrank ℝ F ≤ t^300000) (ν : Law F) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (sk : adjoint X = -X) (b : ‖X‖ ≤ invPower t 137000) (a : |s| ≤ invPower t 137000) :
    probeSq (transverse ν (temp t) x M) (s • 1 + X) ≤ invPower t 119997 := by
  refine (probe_add (transverse_cont ν (temp_pos big) p M)
    (transverse_le ν _ p M) _ _).trans ?_
  linarith only [transverse_skew_small big dim ν p M sk b,transverse_scalar_small big ν p M a,
    invPower_gain big (by decide : 119997 < 119998) (by norm_num : (4:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations
