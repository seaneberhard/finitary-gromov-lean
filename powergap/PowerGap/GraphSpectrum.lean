/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GraphVolume

/-! The Gram determinant of the graph kernel is a product of numbers in the unit interval. Their first two moments are read off from two traces. -/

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

variable {ι : Type} [Fintype ι] {b : OrthonormalBasis ι ℝ E} {a : ι → ℝ}

theorem graph_adjoint_det (X : E →L[ℝ] E) :
    LinearMap.det (adjoint X).toLinearMap = LinearMap.det X.toLinearMap := by
  let e := stdOrthonormalBasis ℝ E
  rw [← adjoint_toLinearMap,← LinearMap.det_toMatrix e.toBasis,LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]

theorem graph_gram_det (X : E →L[ℝ] E) :
    LinearMap.det (adjoint X*X).toLinearMap = LinearMap.det X.toLinearMap ^ 2 := by
  change LinearMap.det ((adjoint X).toLinearMap*X.toLinearMap) = _
  rw [map_mul,graph_adjoint_det,sq]

omit [FiniteDimensional ℝ E] in
theorem graph_diagonal_det (h : Diagonal b X a) :
    LinearMap.det X.toLinearMap = ∏ i, a i := by
  classical
  rw [← LinearMap.det_toMatrix b.toBasis]
  have m : LinearMap.toMatrix b.toBasis b.toBasis X.toLinearMap = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply,b.coe_toBasis,
      coe_coe,h.eval,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    by_cases e : i = j
    · subst j
      simp
    · simp [e]
  rw [m,Matrix.det_diagonal]

omit [FiniteDimensional ℝ E] in
theorem graph_diagonal_traces (h : Diagonal b X a) :
    realTr X = ∑ i, a i ∧ realTr (X-X*X) = ∑ i, a i*(1-a i) := by
  rw [realTr_basis b,realTr_basis b]
  constructor
  · apply sum_congr rfl
    intro i _
    rw [h.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one]
  apply sum_congr rfl
  intro i _
  change ⟪X (b i)-X (X (b i)),b i⟫ = _
  rw [h.eval,map_smul,h.eval,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one]
  ring

def midpointSquare (U : Rot E) := adjoint (halfSum U)*halfSum U

theorem mid_left (U : Rot E) : adjoint (op U)*op U = 1 := by
  rw [counit]
  change op U⁻¹ * op U = _
  rw [← map_mul,inv_mul_cancel,map_one]

theorem mid_right (U : Rot E) : op U*adjoint (op U) = 1 := by
  rw [counit]
  change op U * op U⁻¹ = _
  rw [← map_mul,mul_inv_cancel,map_one]

theorem midpoint_eq (U : Rot E) :
    midpointSquare U = (4:ℝ)⁻¹ • (1+op U+adjoint (op U)+1) := by
  rw [midpointSquare,halfSum,map_smulₛₗ,map_add,adj_id,starRingEnd_apply,star_trivial,smul_mul_assoc,
    mul_smul_comm,smul_smul,add_mul,one_mul,mul_add,mul_one,mid_left,← add_assoc]
  norm_num

theorem midpoint_gap (U : Rot E) :
    midpointSquare U-midpointSquare U*midpointSquare U =
      (16:ℝ)⁻¹ • (1+1-op (U*U)-adjoint (op (U*U))) := by
  rw [midpoint_eq,map_mul,transpose_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [add_mul,mul_add,one_mul,mul_one,mid_left,mid_right]
  module

theorem midpoint_traces [Nontrivial E] (U : Rot E) :
    tau (midpointSquare U) = (1+tau (op U))/2 ∧
    tau (midpointSquare U-midpointSquare U*midpointSquare U) = (1-tau (op (U*U)))/8 := by
  rw [midpoint_gap,midpoint_eq]
  simp only [map_smul,map_add,map_sub,tau_adj,tau_one,smul_eq_mul]
  constructor <;> ring

omit [FiniteDimensional ℝ E] in
theorem midpoint_contract (U : Rot E) (x : E) (p : ‖x‖ = 1) :
    ‖halfSum U x‖^2 ≤ 1 := by
  have q : ‖halfSum U x‖ ≤ 1 := by
    rw [halfSum,smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
    change 2⁻¹ * ‖x+U x‖ ≤ 1
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
    rw [U.norm_map,p]
    norm_num
  exact pow_le_one₀ (norm_nonneg _) q

end Sketch
end BGT.Gap.Power.Rotations
