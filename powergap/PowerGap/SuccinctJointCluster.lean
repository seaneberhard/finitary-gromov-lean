/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctNearScalar

/-! A cluster in which all relative elements from one center have trace near the unit circle has small operator-norm diameter cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

theorem near_scalar_price [Nontrivial E] {u : ℕ} (big : 6000001 ≤ t) (d : finrank ℝ E ≤ t^(2122989+u))
    (s : ScalarList J K) (U : Rot E) (e : ∀ x ∈ a, 1-bias J (U⁻¹*R x) ≤ invPower t u) :
    price a R ((weak big).ρ 0) ≤ 2^(32+40*(t^2122994*finrank ℝ E)) := by
  let V := fun x => U⁻¹*R x
  have h := coordinate_price a V s
  have k := factor_cost (T := fun x => deviation J (V x)) (u := a) (r := t^2122994)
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
    d*t^2122995+(32+40*(t^2122994*d)) < d*t^2122997 := by
  have tp : 0 < t := by omega
  have one : 1 ≤ d*t^2122995 := Nat.mul_pos dp (pow_pos tp _)
  have small : t^2122994*d ≤ d*t^2122995 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide))
  have a : 74*(d*t^2122995) ≤ d*t^2122996 := by
    rw [mul_left_comm,pow_succ' t 2122995]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  exact lt_of_lt_of_le (by omega : d*t^2122995+(32+40*(t^2122994*d)) < d*t^2122996)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by decide)))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The exterior products of orthonormal graph frames give a Gram matrix whose entries are determinants of averaged relative rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! The Gram determinant of the graph kernel is a product of numbers in the unit interval. Their first two moments are read off from two traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! A low first trace and a second trace close to one imply a small exterior inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Normalized mean-square distance to the scalar projection controls the error in factoring a product trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Concentrating the squared traces in one small disk forces relative traces to be almost real. A large remaining trace then fixes the phase of its square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

set_option exponentiation.threshold 25000000
variable {t n d : ℕ}

theorem pair_aligned (p : ScalarList J K) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U ε) (v : PhaseClose J V ε)
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ ε) :
    ‖rotTrace J (U⁻¹*V) - conj (rotTrace J (U⁻¹*V))‖ ≤ 13*ε := by
  let W := U⁻¹*V⁻¹
  have a := u W
  have b := v W
  have r : rotTrace J (U*U*W) = conj (rotTrace J (U⁻¹*V)) := by
    rw [← rotTrace_inv p,mul_inv_rev,inv_inv,← rotTrace_cycle p c]
    congr 1
    unfold W
    group
  have s : rotTrace J (V*V*W) = rotTrace J (U⁻¹*V) := by
    rw [mul_assoc,rotTrace_cycle p d,← rotTrace_cycle p d U⁻¹]
    congr 1
    unfold W
    group
  rw [r] at a
  rw [s] at b
  have z : ‖rotTrace J (V*V)*rotTrace J W-rotTrace J (U*U)*rotTrace J W‖ ≤ ε := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (rotTrace_bound p W)).trans e
  rw [norm_sub_rev] at a
  have m := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add z a)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add b m).trans_eq (by ring))

theorem pair_real (p : ScalarList J K) (v : PhaseClose J V ε)
    (e : ‖rotTrace J V - conj (rotTrace J V)‖ ≤ 13*ε) :
    (1-tau (op (V*V)))*|tau (op V)| ≤ 19*ε := by
  have w := v V⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one,rotTrace_inv p] at w
  have r : ‖rotTrace J (V*V)*conj (rotTrace J V)-rotTrace J (V*V)*rotTrace J V‖ ≤
      13*ε := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rotTrace_bound p _)).trans e
  have l := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add w r)
  rw [← one_sub_mul,norm_mul] at l
  have t : 1-tau (op (V*V)) ≤ ‖1-rotTrace J (V*V)‖ := by
    simpa only [rotTrace,Complex.sub_re,Complex.one_re,ctau_re] using
      Complex.re_le_norm (1-rotTrace J (V*V))
  exact (mul_le_mul t (Complex.abs_re_le_norm (rotTrace J V)) (abs_nonneg _) (norm_nonneg _)).trans
    (l.trans_eq (by ring))

theorem phase_excluded [Nontrivial E] (p : ScalarList J K) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U ε) (v : PhaseClose J V ε) (w : PhaseClose J (U⁻¹*V) ε)
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ ε)
    (lo : 0 < |tau (op (U⁻¹*V))|) (hi : tau (op (U⁻¹*V)) ≤ 1/5)
    (s0 : 0 < s) (s1 : s ≤ 1) (cost : 19*ε ≤ s^4*|tau (op (U⁻¹*V))|) :
    ⟪blade U,blade V⟫^2 ≤ s^finrank ℝ E := by
  have l := pair_real p w (pair_aligned p c d u v e)
  rw [blade_inner]
  exact graph_decay s0 s1 hi (le_of_mul_le_mul_right (l.trans cost) lo)

theorem phase_slack (big : 6000001 ≤ t) {a i z : ℕ} (h : (z+1)*4+(i+4) < a) :
    19*invPower t a ≤ invPower t (z+1)^4*invPower t (i+4) := by
  have e : invPower t (z+1)^4 = invPower t ((z+1)*4) := by
    rw [invPower,invPower,inv_pow,power,power,pow_mul]
    push_cast
    rfl
  rw [e,invPower_mul]
  exact invPower_gain big h (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A rank estimate for the product of an ordinary spherical code kernel and an auxiliary Gram kernel. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

variable [Fintype α] [Fintype β]

def wedgePowers (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (x : E) (y : F) (a : Sym α k × (Fin m → β)) : ℝ :=
  powers b x a.1 * ∏ j, ⟪y,c (a.2 j)⟫

theorem wedgePowers_dot (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (x z : E) (y w : F) (k m : ℕ) :
    ∑ a : Sym α k × (Fin m → β), wedgePowers b c x y a*wedgePowers b c z w a =
      ⟪x,z⟫^k * ⟪y,w⟫^m := by
  have aux : ∑ j : Fin m → β, (∏ i, ⟪y,c (j i)⟫)*(∏ i, ⟪w,c (j i)⟫) = ⟪y,w⟫^m := by
    have h := Fintype.prod_sum (ι := Fin m) (κ := fun _ => β)
      (fun _ i => ⟪y,c i⟫*⟪w,c i⟫)
    simp only [prod_mul_distrib] at h
    rw [← h,prod_const,card_univ,Fintype.card_fin]
    congr 1
    rw [← c.sum_inner_mul_inner y w]
    exact sum_congr rfl fun i _ => congrArg (fun z => ⟪y,c i⟫*z) (real_inner_comm _ _)
  rw [Fintype.sum_prod_type,← powers_dot b,← aux,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem joint_gram_rank (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (f : I → E) (g : I → F) (k m : ℕ)
    (p : ∀ i ∈ s, ‖f i‖ = 1) (q : ∀ i ∈ s, ‖g i‖ = 1) :
    (s.card:ℝ)^2 ≤ ((Fintype.card α+k-1).choose k * (Fintype.card β:ℝ)^m) *
      ∑ i ∈ s, ∑ j ∈ s, (⟪f i,f j⟫^2)^k * (⟪g i,g j⟫^2)^m := by
  have r := gram_rank (fun i => (wedgePowers b c (f i) (g i) : Sym α k × (Fin m → β) → ℝ)) s (by
    intro i hi
    rw [wedgePowers_dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,p i hi,q i hi]
    simp)
  simp only [wedgePowers_dot,Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,mul_comm k 2,mul_comm m 2] at r ⊢
  exact r

theorem gram_count (s : Finset I) (f : I → I → ℝ) (D : ℕ) (c : ℝ)
    (p : ∀ i ∈ s, f i i = 1) (q : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j ≤ c)
    (bound : (s.card:ℝ)^2 ≤ D*∑ i ∈ s, ∑ j ∈ s, f i j)
    (small : 2*D*c ≤ 1) (pos : 0 ≤ c) :
    s.card ≤ 2*D := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  have r : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ (s.card:ℝ)^2*c+s.card := by
    refine le_trans (b := ∑ _ ∈ s, ((s.card:ℝ)*c+1)) (sum_le_sum ?_) ?_
    · intro i hi
      have e : ∑ j ∈ s, (c + if i = j then (1:ℝ) else 0) = (s.card:ℝ)*c+1 := by
        simp [sum_add_distrib,hi]
      rw [← e]
      apply sum_le_sum
      intro j hj
      by_cases h : i = j
      · subst j
        simpa [p i hi] using pos
      simp [h,q i hi j hj h]
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have z := bound.trans (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
  have e := mul_le_mul_of_nonneg_left small (sq_nonneg (s.card:ℝ))
  have a : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have w : (s.card:ℝ) ≤ 2*D := by
    apply le_of_mul_le_mul_left _ a
    linarith only [z,e]
  exact_mod_cast w

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The graph factor has dimension at most four to the power d. A small adjustment of the angular parameter pays for 256 graph copies per block of d ordinary factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

set_option exponentiation.threshold 25000000
variable {t d n r i j z : ℕ}

theorem blade_copies (size : r ≤ 2^(2*d)) :
    r^(256*t^j) ≤ 2^(512*(d*t^j)) := by
  refine (Nat.pow_le_pow_left size _).trans_eq ?_
  rw [← pow_mul]
  congr 1
  ring

theorem blade_angle (big : 6000001 ≤ t) (size : r ≤ 2^(2*d)) :
    (r:ℝ)^(256*t^j)*invPower t (i+16)^(2*(d*t^j)) ≤ invPower t i^(2*(d*t^j)) := by
  have a : (r:ℝ)^(256*t^j) ≤ power t 16^(2*(d*t^j)) := by
    have b : 2^(512*(d*t^j)) ≤ (t^16)^(2*(d*t^j)) := by
      rw [← pow_mul,← mul_assoc 16,show (16:ℕ)*2=32 by decide,
        show (512:ℕ)*(d*t^j) = 16*(32*(d*t^j)) by ring,pow_mul]
      exact Nat.pow_le_pow_left (by omega : 2^16 ≤ t) _
    unfold power
    exact_mod_cast (blade_copies size).trans b
  refine (mul_le_mul_of_nonneg_right a
    (pow_nonneg (invPower_pos big _).le _)).trans_eq ?_
  rw [← mul_pow,← invPower_mul,mul_left_comm,show invPower t 16 = (power t 16)⁻¹ from rfl,
    mul_inv_cancel₀ (power_pos big _).ne',mul_one]

theorem wedge_small (big : 6000001 ≤ t) (dp : 0 < d) (size : n ≤ d*t^3000001)
    (rank : r ≤ 2^(2*d)) (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 3000002) :
    2*(((n+d*t^j-1).choose (d*t^j)*r^(256*t^j):ℕ):ℝ) *
      invPower t (i+16)^(2*(d*t^j)) ≤ 1 := by
  have tp : 0 < t := by omega
  have cheap : 8*((n+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(n+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add,room,pow_succ' t 3000001,mul_left_comm]
      refine le_trans (b := 16*(d*t^3000001)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp (show j ≤ 3000001 by omega))
        omega
      · exact Nat.mul_le_mul_right _ (by omega)
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (Nat.ne_of_gt hj) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  refine le_trans ?_ (small_binomial _ _ two cheap)
  rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc,mul_assoc (2*_:ℝ)]
  have b := invPower_pos big (i+16)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (blade_angle big rank) (by positivity) (by positivity)

theorem wedge_cost (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (size : n ≤ d*t^3000001) (rank : r ≤ 2^(2*d)) (hj : j ≤ 3000001) :
    2*((n+d*t^j-1).choose (d*t^j)*r^(256*t^j)) ≤ 2^(d*t^(j+4)) := by
  rw [← Nat.mul_assoc]
  have c := angular_rectangle_cost big (by decide : 0 ≤ 6000002) hj dim dp size
  have w : 2 ≤ 4*t^0 := by simp
  refine (Nat.mul_le_mul ((Nat.mul_le_mul_right _ w).trans c) (blade_copies rank)).trans ?_
  rw [← pow_add,mul_left_comm 512,← mul_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  rw [show j+4 = j+3+1 by omega,pow_succ' t (j+3)]
  have a := Nat.pow_le_pow_right (by omega : 0 < t) (show j ≤ j+3 by omega)
  have b := Nat.mul_le_mul_right (t^(j+3)) (by omega : 513 ≤ t)
  omega

theorem blade_gain (big : 6000001 ≤ t) (j d : ℕ) (enough : 2*(i+16) ≤ 256*z) :
    (invPower t z^d)^(256*t^j) ≤ invPower t (i+16)^(2*(d*t^j)) := by
  have p (a b : ℕ) : invPower t a ^ b = invPower t (a*b) := by
    rw [invPower,invPower,inv_pow,power,power,pow_mul]
    push_cast
    rfl
  rw [← pow_mul,p,p]
  apply invPower_mono big
  have q := Nat.mul_le_mul_right (d*t^j) enough
  refine le_trans ?_ (q.trans ?_) <;> exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Select a large subfamily where neither of the two Gram entries is too small, measured from one common center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

set_option exponentiation.threshold 25000000
variable {t d n r i j z : ℕ}

theorem score_net (s : Finset I) (H : I → I → ℝ) (c : ℝ) (sym : ∀ i j, H i j = H j i)
    (self : ∀ i ∈ s, c ≤ H i i) :
    ∃ b ⊆ s, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → H i j < c) ∧
      ∀ i ∈ s, ∃ j ∈ b, c ≤ H j i := by
  classical
  let sep := fun t : Finset I => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → H i j < c
  have ok : (s.powerset.filter sep).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [sep]⟩⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image _ Finset.card ok
  obtain ⟨ts,good⟩ := mem_filter.mp ht
  have subset := mem_powerset.mp ts
  refine ⟨t,subset,good,?_⟩
  intro i hi
  by_contra! far
  have miss : i ∉ t := fun mem => (self i hi).not_gt (far _ mem)
  have ht' : insert i t ∈ s.powerset.filter sep := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi subset),?_⟩
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|hjt <;> rcases mem_insert.mp hk with rfl|hkt
    · exact (ne rfl).elim
    · rw [sym]; exact far _ hkt
    · exact far _ hjt
    exact good _ hjt _ hkt ne
  have z := maximal _ ht'
  rw [card_insert_of_notMem miss] at z
  omega

variable [Finite I] {Z : Type} [NormedAddCommGroup Z]

theorem score_cluster (s : Finset I) (ne : s.Nonempty) (A : I → Z) (ρ : ℝ)
    (H : I → I → ℝ) (c : ℝ) (sym : ∀ i j, H i j = H j i)
    (self : ∀ i ∈ s, c ≤ H i i)
    (cost_bound : ∀ b ⊆ s, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → H i j < c) → b.card ≤ n) :
    ∃ r ⊆ s, ∃ j ∈ s, cost s A ρ ≤ n*cost r A ρ ∧ ∀ i ∈ r, c ≤ H j i := by
  classical
  obtain ⟨b,hb,e,v⟩ := score_net s H c sym self
  have ex (i : I) : ∃ j, i ∈ s → j ∈ b ∧ c ≤ H j i := by
    by_cases u : i ∈ s
    · obtain ⟨j,hj,w⟩ := v i u
      exact ⟨j,fun _ => ⟨hj,w⟩⟩
    exact ⟨i,fun z => (u z).elim⟩
  choose g hg using ex
  obtain ⟨l,injl⟩ := number_labels I
  obtain ⟨r,sub,⟨i,hi⟩,p,m⟩ := select_color (fun k => l (g k)) s A ρ ne
  have k : (s.image (fun k => l (g k))).card ≤ n := by
    refine (card_le_card (t := b.image l) ?_).trans
      (card_image_le.trans (cost_bound b hb e))
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (hg z hz).1
  refine ⟨r,sub,g i,hb (hg i (sub hi)).1,p.trans (Nat.mul_le_mul_right _ k),?_⟩
  intro j hj
  rw [injl (m i hi j hj)]
  exact (hg j (sub hj)).2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem joint_cluster (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (size : finrank ℝ E ≤ d*t^3000001) (rank : finrank ℝ F ≤ 2^(2*d))
    (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 3000002)
    (p : ∀ i ∈ s, ‖f i‖ = 1) (q : ∀ i ∈ s, ‖g i‖ = 1)
    (ne : s.Nonempty) (A : I → Z) (ρ : ℝ) :
    ∃ r ⊆ s, ∃ l ∈ s, cost s A ρ ≤ 2^(d*t^(j+4))*cost r A ρ ∧
      ∀ u ∈ r, invPower t (i+16)^(2*(d*t^j)) ≤
        (⟪f l,f u⟫^2)^(d*t^j)*(⟪g l,g u⟫^2)^(256*t^j) := by
  let H := fun (l u : I) => (⟪f l,f u⟫^2)^(d*t^j)*(⟪g l,g u⟫^2)^(256*t^j)
  let c := invPower t (i+16)^(2*(d*t^j))
  have h (l : I) (hl : l ∈ s) : H l l = 1 := by
    simp [H,p l hl,q l hl]
  refine score_cluster s ne A ρ H c (fun l u => by
    unfold H; rw [real_inner_comm (f l),real_inner_comm (g l)]) ?_ ?_
  · intro l hl
    rw [h l hl]
    exact pow_le_one₀ (invPower_pos big _).le ((invPower_tiny big (by omega)).trans (by norm_num))
  intro b sub e
  refine le_trans ?_ (wedge_cost big dp dim size rank (by omega : j ≤ 3000001))
  apply gram_count b H _ c (fun l hl => h l (sub hl))
    (fun l hl u hu neq => (e l hl u hu neq).le) _ (wedge_small big dp size rank hi hj room)
    (pow_nonneg (invPower_pos big _).le _)
  have g₀ := joint_gram_rank (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ F)
    f g (d*t^j) (256*t^j) (s := b) (fun l hl => p l (sub hl)) (fun l hl => q l (sub hl))
  simpa only [H,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] using g₀

theorem score_first {x y : ℝ} (kp : 0 < k)
    (q : |y| ≤ 1) (h : θ^(2*k) ≤ (x^2)^k*(y^2)^m) : θ ≤ |x| := by
  have v := h.trans (mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _)
    (pow_le_one₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) q)))
  rw [← sq_abs x,← pow_mul] at v
  exact le_of_not_gt fun e => v.not_gt (pow_lt_pow_left₀ e (abs_nonneg _) (by positivity))

theorem score_second {x y : ℝ} (big : 6000001 ≤ t) (dp : 0 < d)
    (enough : 2*(i+16) ≤ 256*z) (q : |x| ≤ 1)
    (h : invPower t (i+16)^(2*(d*t^j)) ≤ (x^2)^(d*t^j)*(y^2)^(256*t^j)) :
    invPower t (z+1)^d < y^2 := by
  have e := (blade_gain big j d enough).trans (h.trans
    (mul_le_of_le_one_left (pow_nonneg (sq_nonneg _) _)
      (pow_le_one₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) q))))
  have c : invPower t (z+1) < invPower t z := by
    linarith only [invPower_gain big (by omega : z < z+1) (by norm_num : (2:ℝ) ≤ 6000001),
      invPower_pos big (z+1)]
  refine lt_of_lt_of_le (pow_lt_pow_left₀ c (invPower_pos big _).le dp.ne') ?_
  have tp : 0 < t := by omega
  exact le_of_not_gt fun f => e.not_gt (pow_lt_pow_left₀ f (sq_nonneg _) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
