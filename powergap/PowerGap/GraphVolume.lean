/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarCluster
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-! The exterior products of orthonormal graph frames give a Gram matrix whose entries are determinants of averaged relative rotations. -/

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

set_option exponentiation.threshold 25000000
variable {t n d : ℕ}

abbrev Blade (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ↥(⋀[ℝ]^(finrank ℝ E) (WithLp 2 (E × E)))

def graphFrame (U : Rot E) (x : E) : WithLp 2 (E × E) :=
  (√2)⁻¹ • WithLp.toLp 2 (x,U x)

def blade (U : Rot E) : Blade E :=
  exteriorPower.ιMulti ℝ _ fun i => graphFrame U (stdOrthonormalBasis ℝ E i)

def halfSum (U : Rot E) : E →L[ℝ] E := (2:ℝ)⁻¹ • (1+op U)

theorem blade_dim :
    finrank ℝ (Blade E) ≤ 2^(2*finrank ℝ E) := by
  have c := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toLinearEquiv.finrank_eq
  rw [finrank_prod,← two_mul] at c
  rw [exteriorPower.finrank_eq,c]
  exact Nat.choose_le_two_pow _ _

omit [FiniteDimensional ℝ E] in
theorem graph_pair (U V : Rot E) (x y : E) :
    ⟪graphFrame U x, graphFrame V y⟫ = ⟪x, halfSum (U⁻¹*V) y⟫ := by
  rw [graphFrame,graphFrame,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← mul_inv,← sq,Real.sq_sqrt (by norm_num),WithLp.prod_inner_apply]
  change (2:ℝ)⁻¹ * (⟪x,y⟫+⟪U x,V y⟫) = _
  have h := U.inner_map_map x ((U⁻¹*V) y)
  change ⟪U x,(U * (U⁻¹*V)) y⟫ = _ at h
  rw [mul_inv_cancel_left] at h
  rw [h,halfSum,smul_apply,real_inner_smul_right,add_apply,op_apply,inner_add_right]
  rfl

theorem blade_inner (U V : Rot E) :
    ⟪blade U, blade V⟫ = LinearMap.det (halfSum (U⁻¹*V)).toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [blade,blade,exteriorPower.inner_ιMulti_ιMulti,← Matrix.det_transpose,
    ← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  rw [Matrix.transpose_apply,Matrix.of_apply,graph_pair,
    LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.coe_toBasis,b.repr_apply_apply]
  rfl

theorem blade_unit (U : Rot E) : ‖blade U‖ = 1 := by
  have h : halfSum (1 : Rot E) = 1 := by
    rw [halfSum,map_one,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have w := blade_inner U U
  rw [inv_mul_cancel,h,real_inner_self_eq_norm_sq] at w
  change _ = LinearMap.det (1 : E →ₗ[ℝ] E) at w
  rw [map_one] at w
  nlinarith only [w,norm_nonneg (blade U)]

end Sketch
end BGT.Gap.Power.Rotations
