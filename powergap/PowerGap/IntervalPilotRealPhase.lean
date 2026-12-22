/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PowerGap.IntervalPilotRectangularFactors
public import PowerGap.PilotPrelude

/-! A diameter cover of a family of near-low-rank maps using one common pair of rectangular spaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {r : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem rectangle_distance {A C : F →L[ℝ] E} {B D : E →L[ℝ] F}
    (a : ‖A‖ ≤ 2) (d : ‖D‖ ≤ 1) (u : ‖B-D‖ ≤ ε) (v : ‖A-C‖ ≤ ε) :
    ‖A.comp B - C.comp D‖ ≤ 3*ε := by
  rw [← sub_add_sub_cancel _ (A.comp D),← comp_sub,← sub_comp]
  refine (norm_add_le _ _).trans ?_
  have h := (opNorm_comp_le A (B-D)).trans
    (mul_le_mul a u (norm_nonneg _) (by norm_num))
  have g := (opNorm_comp_le (A-C) D).trans
    ((mul_le_of_le_one_right (norm_nonneg _) d).trans v)
  exact (add_le_add h g).trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem dist_through (X Y M N : E →L[ℝ] E) :
    ‖X-Y‖ ≤ ‖X-M‖ + ‖M-N‖ + ‖Y-N‖ := by
  simp only [← dist_eq_norm]
  exact (dist_triangle X N Y).trans
    (add_le_add (dist_triangle X M N) (dist_comm N Y).le)

variable {I : Type} [Finite I] {u : Finset I} {T : I → E →L[ℝ] E}

theorem rectangle_cost (u : Finset I) (V : I → F →L[ℝ] E)
    (v : ∀ i ∈ u, ‖V i‖ ≤ 2) :
    cost u V (1/100000) ≤ 2^(20*(finrank ℝ F * finrank ℝ E)) := by
  have l := volume_cost u V (by norm_num : (0:ℝ) < 1/400000)
    (by norm_num : (1/400000+1/400000)+(1/400000+1/400000) ≤ (1:ℝ)/100000)
    (by norm_num : (2:ℝ)+1/400000 ≤ 2^20*(1/400000)) v
  rwa [← (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] E) ≃ₗ[ℝ] F →L[ℝ] E).finrank_eq,
    Module.finrank_linearMap] at l

theorem factor_cost (b : ∀ i ∈ u, ‖T i‖ ≤ 2)
    (a : ∀ i ∈ u, realTr (adjoint (T i)*T i) ≤ (r:ℝ)*(1/100000)^2) :
    cost u T (1/10000) ≤ 2^(40*(r * finrank ℝ E)) := by
  classical
  let F := EuclideanSpace ℝ (Fin r)
  have ex (i : I) : ∃ (X : F →L[ℝ] E) (Y : E →L[ℝ] F),
      ‖X‖ ≤ 2 ∧ ‖Y‖ ≤ 1 ∧ (i ∈ u → ‖T i-X.comp Y‖ ≤ 1/100000) := by
    by_cases h : i ∈ u
    · obtain ⟨X,Y,x,y,e⟩ := singular_factors (by norm_num) (b i h) (a i h)
      exact ⟨X,Y,x,y,fun _ => e⟩
    exact ⟨0,0,by simp,by simp,fun l => (h l).elim⟩
  choose X Y h using ex
  have v := rectangle_cost u X (fun i _ => (h i).1)
  have w := rectangle_cost u Y (fun i _ => (h i).2.1.trans (by norm_num))
  refine (joint_cost u T X Y (σ := 1/100000) ?_).trans
    ((Nat.mul_le_mul v w).trans_eq ?_)
  swap
  · unfold F
    rw [finrank_euclideanSpace_fin,Nat.mul_comm _ r,← pow_add]
    congr 1
    ring
  intro i hi j hj c d
  have m := rectangle_distance (h i).1 (h j).2.1 d c
  exact (dist_through _ _ _ _).trans ((add_le_add (add_le_add
    ((h i).2.2 hi) m) ((h j).2.2 hj)).trans (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For an almost maximal scalar trace, subtract its exact scalar projection. The trace of the Gram matrix of the remainder pays for two short rectangular factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

set_option exponentiation.threshold 1500000
variable {t i h : ℕ} {big : 6000001 ≤ t}

def deviation (J : E →L[ℝ] E) (V : Rot E) := op V - scaleMatrix J (ctau J (op V))

theorem scale_difference (h : J = 0 ∨ Imaginary J) (z w : ℂ) :
    ‖scaleMatrix J z-scaleMatrix J w‖ ≤ ‖z-w‖ := by
  have x : scaleMatrix J z-scaleMatrix J w = scaleMatrix J (z-w) := by
    simp only [scaleMatrix,Complex.sub_re,Complex.sub_im,sub_smul]
    abel
  rw [x]
  exact scale_bound h _

theorem deviation_norm (s : ScalarList J K) (V : Rot E) :
    ‖deviation J V‖ ≤ 2 := by
  have a := (scale_bound (scalar_cases s).1 _).trans (ctau_small s (norm_op V))
  exact (norm_sub_le _ _).trans ((add_le_add (norm_op V) a).trans_eq (by norm_num))

theorem rank_room {u : ℕ} (big : 6000001 ≤ t) :
    power t (287389+u) * (2*invPower t u) ≤ power t 287394 * (1/100000)^2 := by
  rw [mul_left_comm,show power t (287389+u) * invPower t u = power t 287389 by
    rw [invPower,← div_eq_mul_inv,div_eq_iff (power_pos big _).ne',power_mul]]
  have a := power_gain big (by decide : 287389 < 287390) (by norm_num : (200000:ℝ) ≤ 6000001)
  have b := power_gain big (by decide : 287390 < 287394) (by norm_num : (100000:ℝ) ≤ 6000001)
  linarith only [a,b]

variable [Nontrivial E]

theorem deviation_square (s : ScalarList J K) (V : Rot E) :
    ‖frame (deviation J V)‖^2 = 1 - (bias J V)^2 := by
  rw [deviation,frame_sub,norm_sub_sq_real,frame_unit,real_inner_comm,frame_inner,trace_pairing,
    frame_square,ctau_conj_mul (scalar_cases s).1,map_smul,smul_eq_mul,tau_one,bias]
  ring

theorem deviation_trace {u : ℕ} (big : 6000001 ≤ t) (d : finrank ℝ E ≤ t^(287389+u))
    (s : ScalarList J K) (v : 1-bias J V ≤ invPower t u) :
    realTr (adjoint (deviation J V)*deviation J V) ≤
      power t 287394 * (1/100000)^2 := by
  rw [← vec_square,vec_scale,deviation_square s]
  have a : dR E ≤ power t (287389+u) := by unfold dR power; exact_mod_cast d
  have b : 1-bias J V ^2 ≤ 2*invPower t u := by
    linarith only [v,sq_nonneg (1-bias J V)]
  exact (mul_le_mul_of_nonneg_left b (dR_nonneg E)).trans
    ((mul_le_mul_of_nonneg_right a (mul_nonneg (by norm_num) (invPower_pos big _).le)).trans
      (rank_room big))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A cluster in which all relative elements from one center have trace near the unit circle has small operator-norm diameter cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

set_option exponentiation.threshold 1500000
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

theorem near_scalar_price [Nontrivial E] {u : ℕ} (big : 6000001 ≤ t) (d : finrank ℝ E ≤ t^(287389+u))
    (s : ScalarList J K) (U : Rot E) (e : ∀ x ∈ a, 1-bias J (U⁻¹*R x) ≤ invPower t u) :
    price a R ((weak big).ρ 0) ≤ 2^(32+40*(t^287394*finrank ℝ E)) := by
  let V := fun x => U⁻¹*R x
  have h := coordinate_price a V s
  have k := factor_cost (T := fun x => deviation J (V x)) (u := a) (r := t^287394)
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
    d*t^287395+(32+40*(t^287394*d)) < d*t^287397 := by
  have tp : 0 < t := by omega
  have one : 1 ≤ d*t^287395 := Nat.mul_pos dp (pow_pos tp _)
  have small : t^287394*d ≤ d*t^287395 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  have a : 74*(d*t^287395) ≤ d*t^287396 := by
    rw [mul_left_comm,pow_succ' t 287395]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  exact lt_of_lt_of_le (by omega : d*t^287395+(32+40*(t^287394*d)) < d*t^287396)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The exterior products of orthonormal graph frames give a Gram matrix whose entries are determinants of averaged relative rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

set_option exponentiation.threshold 1600000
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The Gram determinant of the graph kernel is a product of numbers in the unit interval. Their first two moments are read off from two traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

set_option exponentiation.threshold 1600000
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A low first trace and a second trace close to one imply a small exterior inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

set_option exponentiation.threshold 1600000
variable {t n d : ℕ}

variable {ι : Type} [Fintype ι] {a : ι → ℝ} {s : ℝ}

theorem graph_small_slots (v : ∀ i, 0 ≤ a i) (w : ∀ i, a i ≤ 1) (p : 0 < s)
    (m : ∑ i, a i ≤ (Fintype.card ι:ℝ)*(3/5))
    (k : (∑ i, a i*(1-a i)) ≤ (Fintype.card ι:ℝ)*s/8) :
    Fintype.card ι ≤ 4*(univ.filter (fun i => a i ≤ s)).card := by
  classical
  have bound : ∑ i, s*(1-a i) ≤ ∑ i, ((if a i ≤ s then s else 0)+a i*(1-a i)) := by
    apply sum_le_sum
    intro i _
    split_ifs with h
    · have k₀ := mul_nonneg (v i) (sub_nonneg.mpr (w i))
      have k₁ := mul_nonneg p.le (v i)
      linarith only [k₀,k₁]
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (sub_nonneg.mpr (w i))
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at bound
  have b := mul_le_mul_of_nonneg_left m p.le
  have u := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) p.le
  have t₀ : (Fintype.card ι:ℝ) ≤ 4*((univ.filter fun i => a i ≤ s).card:ℝ) := by
    apply le_of_mul_le_mul_left _ p
    linarith only [b,u,k,bound]
  exact_mod_cast t₀

theorem graph_product (v : ∀ i, 0 ≤ a i) (w : ∀ i, a i ≤ 1)
    (p : 0 < s) (hs : s ≤ 1)
    (c : Fintype.card ι ≤ 4*(univ.filter (fun i => a i ≤ s^4)).card) :
    ∏ i, a i ≤ s^Fintype.card ι := by
  classical
  refine le_trans (b := ∏ i, if a i ≤ s^4 then s^4 else 1) ?_ ?_
  · refine prod_le_prod₀ (fun i _ => v i) (fun i _ => ?_)
    split_ifs with h
    · exact h
    · exact w i
  rw [← prod_filter,prod_const,← pow_mul]
  exact pow_le_pow_of_le_one p.le hs c

variable [Nontrivial E]

theorem graph_decay (p : 0 < s) (hs : s ≤ 1)
    (m : tau (op U) ≤ 1/5) (k : 1 - tau (op (U*U)) ≤ s^4) :
    LinearMap.det (halfSum U).toLinearMap ^ 2 ≤ s^finrank ℝ E := by
  obtain ⟨b,a,h,v⟩ := gram_diagonal (Y := halfSum U)
  have w (i) : a i ≤ 1 := (gram_length h i).symm.trans_le
    (midpoint_contract U _ (b.orthonormal.norm_eq_one _))
  rw [← graph_gram_det,graph_diagonal_det h]
  refine (graph_product v w p hs ?_).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨c,f⟩ := graph_diagonal_traces h
  obtain ⟨g,r⟩ := midpoint_traces U
  rw [tau_eq,midpointSquare,c,← div_eq_inv_mul,div_eq_iff dR_pos.ne'] at g
  rw [tau_eq,midpointSquare,f,← div_eq_inv_mul,div_eq_iff dR_pos.ne'] at r
  apply graph_small_slots v w (by positivity)
  · rw [Fintype.card_fin,g]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (by linarith) (dR_nonneg E))
  rw [Fintype.card_fin,r]
  change _ ≤ dR E * s^4/8
  linarith only [mul_le_mul_of_nonneg_right k (dR_nonneg E)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Normalized mean-square distance to the scalar projection controls the error in factoring a product trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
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

set_option exponentiation.threshold 1600000
variable {t n d : ℕ}

variable [Nontrivial E]

theorem ctau_frame (p : ScalarList J K) (X : E →L[ℝ] E) :
    ‖ctau J X‖ ≤ ‖frame X‖ := by
  by_cases zero : ‖ctau J X‖ = 0
  · rw [zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
  have e : ‖frame (scaleMatrix J (ctau J X))‖ = ‖ctau J X‖ := by
    have h := frame_square (scaleMatrix J (ctau J X))
    rw [ctau_conj_mul (scalar_cases p).1,map_smul,smul_eq_mul,tau_one,mul_one] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [← sq,← trace_pairing,← frame_inner]
  exact (real_inner_le_norm (frame (scaleMatrix J (ctau J X))) (frame X)).trans_eq (by rw [e])

omit [Nontrivial E] in
theorem ctau_sub (J X Y : E →L[ℝ] E) :
    ctau J (X-Y) = ctau J X - ctau J Y := by
  apply Complex.ext <;> simp [ctau,mul_sub]

omit [Nontrivial E] in
theorem ctau_scale_product (p : ScalarList J K) (X Y : E →L[ℝ] E) :
    ctau J (scaleMatrix J (ctau J X)*Y) = ctau J X * ctau J Y := by
  rcases (scalar_cases p).1 with h | h
  · subst J
    simp [ctau_zero,scaleMatrix]
  have e := ctau_imaginary h Y
  rw [scaleMatrix,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
  conv_rhs => rw [← Complex.re_add_im (ctau J X),add_mul,mul_assoc,← e]
  apply Complex.ext <;> simp [ctau,mul_add]

def rotTrace (J : E →L[ℝ] E) (V : Rot E) := ctau J (op V)

theorem rotTrace_error (p : ScalarList J K) (U V : Rot E) :
    ‖rotTrace J (U*V) - rotTrace J U * rotTrace J V‖ ≤ ‖frame (deviation J U)‖ := by
  have x := ctau_frame p (deviation J U * op V)
  rw [frame_right] at x
  unfold rotTrace
  rw [map_mul,← ctau_scale_product p,← ctau_sub,← sub_mul]
  exact x

omit [Nontrivial E] in
theorem rotTrace_bound (p : ScalarList J K) (V : Rot E) : ‖rotTrace J V‖ ≤ 1 :=
  ctau_small p (norm_op _)

omit [Nontrivial E] in
theorem rotTrace_inv (p : ScalarList J K) (V : Rot E) :
    rotTrace J V⁻¹ = conj (rotTrace J V) := by
  rw [rotTrace,rotTrace,← ctau_adj (scalar_skew (scalar_cases p).1),counit]
  rfl

omit [Nontrivial E] in
theorem rotTrace_cycle (p : ScalarList J K) (c : Commute J (op U)) (V : Rot E) :
    rotTrace J (U*V) = rotTrace J (V*U) := by
  rw [rotTrace,rotTrace,map_mul,map_mul,ctau_cycle c.eq (scalar_skew (scalar_cases p).1)]

theorem near_multiplicative (p : ScalarList J K) (s : 0 ≤ ε)
    (e : 1-bias J U ≤ ε^2) (V : Rot E) :
    ‖rotTrace J (U*V) - rotTrace J U * rotTrace J V‖ ≤ 2*ε := by
  refine (rotTrace_error p _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [deviation_square p]
  nlinarith only [e,sq_nonneg (bias J U-1),sq_nonneg ε]

def PhaseClose (J : E →L[ℝ] E) (U : Rot E) (ε : ℝ) : Prop :=
  ∀ V, ‖rotTrace J (U*U*V)-rotTrace J (U*U)*rotTrace J V‖ ≤ 6*ε

theorem phase_close (p : ScalarList J K) (s : 0 ≤ ε)
    (e : 1-bias J U ≤ ε^2 ∨ 1-bias J (U*U) ≤ ε^2) : PhaseClose J U ε := by
  intro V
  rcases e with e|e
  · have a := near_multiplicative p s e
    have l := a (U*V)
    rw [← mul_assoc] at l
    have r : ‖rotTrace J U * (rotTrace J (U*V)-rotTrace J U*rotTrace J V)‖ ≤ 2*ε := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (rotTrace_bound p U)).trans (a V)
    have t : ‖(rotTrace J (U*U)-rotTrace J U*rotTrace J U)*rotTrace J V‖ ≤ 2*ε := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (rotTrace_bound p V)).trans (a U)
    rw [mul_sub,← mul_assoc] at r
    rw [sub_mul] at t
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (rotTrace J U * rotTrace J (U*V)) _)
      ((add_le_add l ?_).trans_eq (by ring : 2*ε+4*ε=6*ε))
    rw [norm_sub_rev] at t
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add r t).trans_eq (by ring))
  exact (near_multiplicative p s e _).trans (by linarith)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Cesàro averaging of twisted powers gives a sharp inverse-length error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

def twistAverage (X : E →L[ℝ] E) (H : ℕ) := (H:ℝ)⁻¹ • ∑ i ∈ range H, X^i

omit [FiniteDimensional ℝ E] in
theorem twist_error (X : E →L[ℝ] E) (H : ℕ) (le : ‖X‖ ≤ 1) :
    ‖(X-1)*twistAverage X H‖ ≤ 2/H := by
  rw [twistAverage,mul_smul_comm,mul_geom_sum,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)⁻¹),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have n : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  have h : ‖X^H‖ ≤ 1 := by
    induction H with
    | zero => rw [pow_zero]; exact n
    | succ i ih =>
      rw [pow_succ]; exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) le).trans ih)
  exact (norm_sub_le _ _).trans ((add_le_add h n).trans_eq (by norm_num))

theorem frame_sum_bound (f : ℕ → E →L[ℝ] E) (H : ℕ) (b : ℝ)
    (h : ∀ j < H, ‖frame (f j)‖ ≤ b) :
    ‖frame (∑ j ∈ range H, f j)‖ ≤ H*b := by
  induction H with
  | zero =>
    have z : frame (0:E →L[ℝ] E) = 0 := by
      simpa only [sub_self] using frame_sub (0:E →L[ℝ] E) 0
    simp [z]
  | succ H ih =>
    have e (X Y : E →L[ℝ] E) : frame (X+Y) = frame X+frame Y := by
      rw [frame,vec_add,smul_add]; rfl
    rw [sum_range_succ,e,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (ih (fun j hj => h j (by omega))) (h H (by omega)))

theorem twist_close (X : E →L[ℝ] E) (pos : 0 < H) (b : ℝ)
    (h : ∀ j < H, ‖frame (X^j - 1)‖ ≤ b) :
    ‖frame (twistAverage X H-1)‖ ≤ b := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast pos
  have q := frame_sum_bound (fun i => X^i-1) H b h
  have a : twistAverage X H - 1 = (H:ℝ)⁻¹ • ∑ i ∈ range H, (X^i-1) := by
    rw [twistAverage,sum_sub_distrib,sum_const,card_range,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hp.ne']
  rw [a,frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)⁻¹),inv_mul_le_iff₀ hp]
  exact q

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Quantitative phase estimates on a single branch of the exponential. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε x y : ℝ} {z w : ℂ}

def unitPhase (x : ℝ) := Complex.exp (Complex.I * x)

theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x

theorem unitPhase_nz (x : ℝ) : unitPhase x ≠ 0 :=
  Complex.exp_ne_zero _

theorem unitPhase_zero : unitPhase 0 = 1 := by simp [unitPhase]

theorem unitPhase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x * unitPhase y := by
  rw [unitPhase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem unitPhase_sub (x y : ℝ) : unitPhase (x-y) = unitPhase x / unitPhase y := by
  rw [unitPhase,Complex.ofReal_sub,mul_sub,Complex.exp_sub]
  rfl

theorem unitPhase_nat (n : ℕ) (x : ℝ) : unitPhase (n*x) = unitPhase x ^ n := by
  unfold unitPhase
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm,Complex.exp_nat_mul]

theorem unitPhase_arg (z : ℂ) : (‖z‖:ℂ) * unitPhase z.arg = z := by
  rw [unitPhase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]

theorem unitPhase_of_unit (e : ‖z‖ = 1) : unitPhase z.arg = z := by
  simpa [e] using unitPhase_arg z

theorem unitPhase_arc (r : |x| ≤ π) :
    |x| ≤ 2 * ‖unitPhase x - 1‖ := by
  have h := Real.mul_abs_le_abs_sin (x := x/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right r (by norm_num))
  have b : 1/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_le_four]
  have y := (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at y
  rw [unitPhase,Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [y]

theorem unitPhase_lip (x y : ℝ) : ‖unitPhase x-unitPhase y‖ ≤ |x-y| := by
  have q := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)
  rw [Real.norm_eq_abs] at q
  change ‖unitPhase (x-y)-1‖ ≤ _ at q
  rwa [unitPhase_sub,div_sub_one (unitPhase_nz y),norm_div,unitPhase_norm,div_one] at q

theorem unitPhase_error (z : ℂ) : ‖z - unitPhase z.arg‖ = |‖z‖-1| := by
  have e : z - unitPhase z.arg = ((‖z‖-1:ℝ):ℂ) * unitPhase z.arg := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,unitPhase_arg]
  rw [e,norm_mul,unitPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Lifting a nearly multiplicative phase on a finite interval to a nearly additive real path. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ}

structure PhasePath (H : ℕ) (ε : ℝ) (w : ℕ → ℂ) : Prop where
  unit : ∀ j, ‖w j‖ = 1
  start : w 0 = 1
  eps : 0 ≤ ε
  tiny : ε ≤ 1/10
  mul : ∀ i j, i+j ≤ H → ‖w (i+j) - w i*w j‖ ≤ ε

def phaseError (w : ℕ → ℂ) (j : ℕ) : ℝ := (w (j+1)/(w j*w 1)).arg

def phaseSum (w : ℕ → ℂ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((w 1).arg + phaseError w i)

theorem PhasePath.nz (p : PhasePath H ε w) (j : ℕ) : w j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [p.unit]; norm_num)

theorem PhasePath.error (p : PhasePath H ε w) (small : j+1 ≤ H) :
    |phaseError w j| ≤ 2*ε := by
  apply (unitPhase_arc (Complex.abs_arg_le_pi _)).trans
  have q : ‖w (j+1)/(w j*w 1)‖ = 1 := by simp [p.unit]
  rw [unitPhase_of_unit q,div_sub_one (mul_ne_zero (p.nz j) (p.nz 1)),
    norm_div,norm_mul,p.unit,p.unit,one_mul,div_one]
  exact mul_le_mul_of_nonneg_left (p.mul _ _ small) (by norm_num)

theorem PhasePath.lift (p : PhasePath H ε w) (j : ℕ) :
    unitPhase (phaseSum w j) = w j := by
  induction j with
  | zero => simp [phaseSum,unitPhase_zero,p.start]
  | succ j ih =>
    have e : phaseSum w (j+1) = phaseSum w j + ((w 1).arg+phaseError w j) :=
      sum_range_succ _ _
    have q : ‖w (j+1)/(w j*w 1)‖ = 1 := by simp [p.unit]
    rw [e,unitPhase_add,ih,unitPhase_add,phaseError,unitPhase_of_unit q,
      unitPhase_of_unit (p.unit 1),← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero (p.nz j) (p.nz 1))]

theorem PhasePath.approx_add (p : PhasePath H ε w) (small : j+k ≤ H) :
    |phaseSum w (j+k)-(phaseSum w j+phaseSum w k)| ≤ 2*ε := by
  induction k with
  | zero => simp [phaseSum,p.eps]
  | succ k ih =>
    have s := ih (by omega)
    have u := p.error (j := j+k) (by omega)
    have v := p.error (j := k) (by omega)
    have e (i : ℕ) : phaseSum w (i+1) = phaseSum w i + ((w 1).arg+phaseError w i) :=
      sum_range_succ _ _
    have r : |phaseSum w (j+(k+1))-(phaseSum w j+phaseSum w (k+1))| ≤ π := by
      rw [← Nat.add_assoc,e,e k]
      rw [abs_le] at s u v ⊢
      constructor <;> linarith only [s,u,v,p.tiny,Real.two_le_pi]
    apply (unitPhase_arc r).trans
    rw [unitPhase_sub,unitPhase_add,p.lift,p.lift,p.lift,
      div_sub_one (mul_ne_zero (p.nz _) (p.nz _)),norm_div,norm_mul,
      p.unit,p.unit,one_mul,div_one]
    exact mul_le_mul_of_nonneg_left (p.mul _ _ small) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Summing a single difference in both orders gives a uniform character approximation with no factor of the interval length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ}

theorem almost_linear (f : ℕ → ℝ) (pos : 0 < H) (le : j ≤ H)
    (nn : 0 ≤ ε) (ap : ∀ i k, i+k ≤ 2*H → |f (i+k) - (f i+f k)| ≤ ε) :
    |f j - j * (f H / H)| ≤ 2*ε := by
  have g (i k : ℕ) (a : i ≤ H) (b : k ≤ H) :
      |(∑ l ∈ range k, f (i+l)) - (k * f i + ∑ l ∈ range k, f l)| ≤ k*ε := by
    have u := sum_le_sum (s := range k) (fun l hl => ap i l (by
      have := mem_range.mp hl
      omega))
    rw [sum_const,card_range,nsmul_eq_mul] at u
    apply le_trans _ u
    have e := abs_sum_le_sum_abs (fun l => f (i+l) - (f i+f l)) (range k)
    rwa [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
  have p := g j H le le_rfl
  have q := g H j le_rfl le
  rw [abs_le] at p q
  have e := sum_range_add f j H
  rw [Nat.add_comm j H,sum_range_add] at e
  have a : 0 < (H:ℝ) := by exact_mod_cast pos
  have r : (j:ℝ)*ε ≤ (H:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast le) nn
  apply le_of_mul_le_mul_right _ a
  rw [← abs_of_pos a,← abs_mul,abs_of_pos a,sub_mul,mul_assoc (j:ℝ),div_mul_cancel₀ _ a.ne',abs_le]
  constructor <;> linarith only [p,q,r,e]

theorem PhasePath.approx (p : PhasePath (2*H) ε w) (pos : 0 < H) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j ≤ H, ‖w j-z^j‖ ≤ 4*ε := by
  refine ⟨unitPhase (phaseSum w H/H),unitPhase_norm _,?_⟩
  intro j hj
  have h := almost_linear (phaseSum w) pos hj (by linarith [p.eps] : 0 ≤ 2*ε)
    (fun i k e => p.approx_add e)
  rw [← p.lift j,← unitPhase_nat j]
  exact (unitPhase_lip _ _).trans (h.trans (by linarith))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Real unit phases have no continuous freedom. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

theorem real_unit_cases (a : ‖u‖ = 1) (b : u.im = 0) : u = 1 ∨ u = -1 := by
  have e : u = (u.re : ℂ) := by apply Complex.ext <;> simp [b]
  have f := a
  rw [e,Complex.norm_real,Real.norm_eq_abs] at f
  rcases abs_cases u.re with g|g
  · have r : u.re = 1 := by linarith
    rw [e,r,Complex.ofReal_one]
    exact Or.inl rfl
  · have r : u.re = -1 := by linarith
    rw [e,r,Complex.ofReal_neg,Complex.ofReal_one]
    exact Or.inr rfl

theorem real_unit_rigid (a : ‖u‖ = 1) (b : u.im = 0)
    (c : ‖v‖ = 1) (d : v.im = 0) (e : ‖u-v‖ ≤ 1/10) : u = v := by
  rcases real_unit_cases a b with rfl|rfl <;>
    rcases real_unit_cases c d with rfl|rfl
  · rfl
  · rw [sub_neg_eq_add,← two_mul,mul_one] at e
    norm_num at e
  · rw [norm_sub_rev,sub_neg_eq_add,← two_mul,mul_one] at e
    norm_num at e
  · rfl

theorem PhasePath.real (p : PhasePath H ε w) (r : ∀ j ≤ H, (w j).im = 0)
    (j : ℕ) (a : j ≤ H) : w j = w 1 ^ j := by
  induction j with
  | zero => simp [p.start]
  | succ j ih =>
    rw [pow_succ,← ih (by omega)]
    exact real_unit_rigid (p.unit _) (r _ a) (by simp [p.unit])
      (by simp [Complex.mul_im,r j (by omega),r 1 (by omega)]) ((p.mul _ _ a).trans p.tiny)

theorem unitPhase_real (a : u.im = 0) : (unitPhase u.arg).im = 0 := by
  by_cases nz : u = 0
  · simp [nz,unitPhase_zero]
  have h := congrArg Complex.im (unitPhase_arg u)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,a] at h
  exact (mul_eq_zero.mp h).resolve_left (norm_ne_zero_iff.mpr nz)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
