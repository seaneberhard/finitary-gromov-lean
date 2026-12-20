/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestrictedField

/-! The second Gaussian chaos estimate holds with the actual energy of the restricted field. -/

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

open ContinuousLinearMap
variable {H : Submodule ℝ F}

variable [Nontrivial F]

theorem Selected.restricted_degree (s : Selected big k u B ν x M T) (H : Submodule ℝ F)
    (e : OrthonormalBasis I ℝ F) :
    arraySq (dyadArray e (projected H (kept ν t x M T))) ≤
      invPower t 8500*meanSq (projected H (kept ν t x M T)) := by
  let f := projected H (kept ν t x M T)
  have c := projected_cont H s.smooth.cont
  have b := projected_le H s.smooth.bound
  have h (z : F) : (∑ i, ‖bundle e f i z‖^2) ≤ 2*(4/dR F)*‖z‖^2 := by
    rw [mul_assoc]
    exact (singleton_le e c b z).trans
      (mul_le_mul_of_nonneg_left (s.projected_axis H z) (by norm_num))
  have p := weighted_criterion e c b (invPower_pos big 8501) h (row_bound e c b)
  have pos : 0 ≤ meanSq f := integral_nonneg (fun _ => sq_nonneg _)
  refine absorb_second big (arraySq_nonneg _) pos ?_ p
  have a : ‖mat (mixed f)‖^2 ≤ invPower t 25836 := by
    have v := pow_le_pow_left₀ (norm_nonneg _)
      ((mixed_projection s.smooth.cont s.smooth.bound H).trans s.mixed_op) 2
    rw [invPower_pow] at v
    exact v
  have d : 4/dR F ≤ invPower t 25836 := dim_discount big (Nat.cast_le.mpr s.family.rank)
  have m := moment_hs c b (div_nonneg (by norm_num) dR_pos.le) (s.projected_axis H)
  unfold f at a
  linarith only [a,d,m]

end Sketch
end BGT.Gap.Power.Rotations
