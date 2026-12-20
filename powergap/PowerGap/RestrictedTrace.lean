/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LargeOrbit

/-! Cyclically exchange compressions and ambient operators, keeping the change of trace normalization explicit. -/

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
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

def plane (L : F →ₗᵢ[ℝ] E) :=
  L.toContinuousLinearMap.comp (adjoint L.toContinuousLinearMap)

def restrictOp (L : F →ₗᵢ[ℝ] E) (V : Rot E) :=
  (adjoint L.toContinuousLinearMap).comp ((op V).comp L.toContinuousLinearMap)

def partTrace (L : F →ₗᵢ[ℝ] E) (V : Rot E) := tau (restrictOp L V)

theorem realTr_rect (A : F →L[ℝ] E) (B : E →L[ℝ] F) :
    realTr (A.comp B) = realTr (B.comp A) :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem plane_small : ‖plane L‖ ≤ 1 := by
  rw [plane]
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) L.norm_toContinuousLinearMap_le).trans
    L.norm_toContinuousLinearMap_le

theorem plane_adj : adjoint (plane L) = plane L := by
  rw [plane,adjoint_comp,adjoint_adjoint]

theorem plane_trace : realTr (plane L) = dR F := by
  rw [plane,realTr_rect,LinearIsometry.adjoint_comp_self,realTr_one]

theorem restrictOp_small (V : Rot E) : ‖restrictOp L V‖ ≤ 1 := by
  rw [restrictOp]
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) L.norm_toContinuousLinearMap_le).trans
    ((opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_op V)).trans L.norm_toContinuousLinearMap_le))

theorem restrictOp_inner (V : Rot E) (x y : F) :
    ⟪restrictOp L V x,y⟫ = ⟪V (L x),L y⟫ := by
  rw [restrictOp,comp_apply,adjoint_inner_left]
  rfl

theorem partTrace_bound (V : Rot E) : |partTrace L V| ≤ 1 :=
  (tau_bound _).trans (restrictOp_small L V)

theorem plane_product (V : Rot E) :
    realTr (op V * plane L) = realTr (restrictOp L V) := by
  change realTr ((op V).comp (L.toContinuousLinearMap.comp (adjoint L.toContinuousLinearMap))) = _
  rw [← comp_assoc,realTr_rect]; rfl

theorem plane_spin (V U : Rot E) :
    realTr (op V*spun (plane L) U) = realTr (restrictOp L (turn V U⁻¹)) := by
  rw [spun,adj_op_inv,← mul_assoc,realTr_comm _ (op U⁻¹),← mul_assoc,← map_mul op,
    ← mul_assoc,← map_mul op,plane_product,turn,inv_inv]

theorem scaled_part [Nontrivial F] (V U : Rot E) :
    tau (op V*spun (plane L) U) = dR F*(dR E)⁻¹ * partTrace L (turn V U⁻¹) := by
  rw [tau_eq,plane_spin,partTrace,tau_eq]
  have p : 0 < dR F := dR_pos
  field_simp

end Sketch
end BGT.Gap.Power.Rotations
