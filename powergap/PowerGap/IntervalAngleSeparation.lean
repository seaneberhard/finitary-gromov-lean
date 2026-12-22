/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalJointCluster
public import PowerGap.IntervalPhaseAverage
public import PowerGap.IntervalPulseCommutator
public import PowerGap.PilotPrelude

/-! Real unit phases have no continuous freedom. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The directions of nearly scalar powers give a phase path. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def powerPhase (J : E →L[ℝ] E) (V : Rot E) (j : ℕ) :=
  unitPhase (rotTrace J (V^j)).arg

def FlatPowers (J : E →L[ℝ] E) (V : Rot E) (H : ℕ) (ε : ℝ) : Prop :=
  ∀ j ≤ H, 1-bias J (V^j) ≤ ε^2

theorem power_phase_error (s : ScalarList J K) (f : FlatPowers J V H ε) (le : j ≤ H) :
    ‖rotTrace J (V^j)-powerPhase J V j‖ ≤ ε^2 := by
  rw [powerPhase,unitPhase_error,abs_of_nonpos (sub_nonpos.mpr (rotTrace_bound s _)),neg_sub]
  exact f j le

theorem power_phase_real (V : Rot E) (j : ℕ) : (powerPhase 0 V j).im = 0 :=
  unitPhase_real (by simp [rotTrace,ctau_zero])

variable [Nontrivial E]

theorem power_phase_path (s : ScalarList J K) (f : FlatPowers J V H ε)
    (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) : PhasePath H (6*ε) (powerPhase J V) := by
  let z := fun i : ℕ => rotTrace J (V^i)
  let u := powerPhase J V
  have a (i : ℕ) : ‖u i‖ = 1 := unitPhase_norm _
  have b (i : ℕ) : ‖z i‖ ≤ 1 := rotTrace_bound s _
  have c (i : ℕ) (hi : i ≤ H) : ‖z i-u i‖ ≤ ε^2 := power_phase_error s f hi
  refine ⟨a,?_,by positivity,by linarith,?_⟩
  · simp [powerPhase,rotTrace,ctau_one (scalar_skew (scalar_cases s).1),unitPhase_zero]
  intro i j e
  have d : ‖z (i+j)-z i*z j‖ ≤ 2*ε := by
    simp only [z,pow_add]
    exact near_multiplicative s nn (f i (by omega)) _
  have g : ‖z i*z j-u i*z j‖ ≤ ε^2 := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (b j)).trans (c i (by omega))
  have l : ‖u i*z j-u i*u j‖ ≤ ε^2 := by
    rw [← mul_sub,norm_mul,a,one_mul]
    exact c j (by omega)
  have m := c (i+j) e
  rw [norm_sub_rev] at m
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z (i+j)) _).trans ((add_le_add m
    ((norm_sub_le_norm_sub_add_norm_sub _ (z i*z j) _).trans (add_le_add d
      ((norm_sub_le_norm_sub_add_norm_sub _ (u i*z j) _).trans (add_le_add g l))))).trans ?_)
  nlinarith only [tiny,nn]

theorem power_phase_approx (s : ScalarList J K) (f : FlatPowers J V (2*H) ε)
    (pos : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (J = 0 → z.im = 0) ∧
      ∀ i ≤ H, ‖rotTrace J (V^i)-z^i‖ ≤ 25*ε := by
  have p := power_phase_path s f nn tiny
  by_cases h : J = 0
  · subst J
    refine ⟨powerPhase 0 V 1,p.unit 1,fun _ => power_phase_real V 1,?_⟩
    intro i hi
    have l : i ≤ 2*H := by omega
    rw [← p.real (fun j _ => power_phase_real V j) i l]
    exact (power_phase_error s f l).trans (by nlinarith)
  obtain ⟨z,a,b⟩ := p.approx pos
  refine ⟨z,a,fun h' => (h h').elim,?_⟩
  intro i hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ (powerPhase J V i) _).trans ?_
  exact (add_le_add (power_phase_error s f (show i ≤ 2*H by omega)) (b i hi)).trans
    (by nlinarith)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Real and complex scalar actions at a unit phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem scale_product (s : ScalarList J K) (a : J = 0 → u.im = 0) (v : ℂ) :
    scaleMatrix J (u*v) = scaleMatrix J u * scaleMatrix J v := by
  rcases (scalar_cases s).1 with h|h
  · subst J
    simp [scaleMatrix,Complex.mul_re,a rfl,mul_smul]
    exact smul_comm _ _ _
  simp only [scaleMatrix,Complex.mul_re,Complex.mul_im,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,h.square]
  module

theorem scale_nat (s : ScalarList J K) (a : J = 0 → u.im = 0) (n : ℕ) :
    scaleMatrix J (u^n) = scaleMatrix J u ^ n := by
  induction n with
  | zero => simp [scaleMatrix]
  | succ n ih => rw [pow_succ',scale_product s a,ih,pow_succ']

theorem scale_unit (s : ScalarList J K) (a : J = 0 → u.im = 0) (b : ‖u‖ = 1) :
    adjoint (scaleMatrix J u)*scaleMatrix J u = 1 ∧
      scaleMatrix J u * adjoint (scaleMatrix J u) = 1 := by
  have e : (‖u‖:ℂ) ^2 = 1 := by simp [b]
  have h : conj u * u = 1 := by rw [Complex.conj_mul',e]
  have c : J = 0 → (conj u).im = 0 := by intro l; simp [a l]
  rw [scale_adj (scalar_skew (scalar_cases s).1),← scale_product s c,← scale_product s a,
    mul_comm u,h]
  simp [scaleMatrix]

omit [FiniteDimensional ℝ E] in
theorem scale_central (c : Commute J X) (u : ℂ) : Commute (scaleMatrix J u) X := by
  change _ * _ = _ * _
  rw [scaleMatrix,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,one_mul,mul_one,c.eq]

theorem scale_symmetric (s : ScalarList J K) (u : ℂ) :
    scaleMatrix J u + adjoint (scaleMatrix J u) = (2*u.re) • (1:E →L[ℝ] E) := by
  rw [scale_adj (scalar_skew (scalar_cases s).1)]
  simp only [scaleMatrix,Complex.conj_re,Complex.conj_im]
  module

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Twisting by the chosen scalar makes the initial powers close to the identity in normalized mean square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem frame_gram (h : adjoint X*X = 1) (Y : E →L[ℝ] E) :
    ‖frame (X*Y)‖ = ‖frame Y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frame_square,frame_square,transpose_mul,mul_assoc,← mul_assoc (adjoint X),h,one_mul]

theorem unitary_power (h : adjoint X*X = 1) (j : ℕ) : adjoint (X^j)*X^j = 1 := by
  induction j with
  | zero => rw [pow_zero,adj_id,one_mul]
  | succ j ih =>
    rw [pow_succ',transpose_mul,mul_assoc,← mul_assoc (adjoint X),h,one_mul,ih]

theorem twist_frame (s : ScalarList J K) (a : J = 0 → u.im = 0) (b : ‖u‖ = 1)
    (c : Commute J (op V)) (j : ℕ) :
    ‖frame ((adjoint (scaleMatrix J u)*op V)^j-1)‖ =
    ‖frame (op (V^j)-scaleMatrix J (u^j))‖ := by
  let R := scaleMatrix J u
  have e := scale_unit s a b
  have d : Commute R (adjoint R*op V) := by
    have k : Commute R (adjoint R) := e.2.trans e.1.symm
    exact k.mul_right (scale_central c _)
  rw [← frame_gram (unitary_power e.1 j),mul_sub,mul_one,← d.mul_pow,← mul_assoc,e.2,
    one_mul,map_pow,scale_nat s a]

variable [Nontrivial E]

theorem frame_scalar_approx (s : ScalarList J K) (a : 0 ≤ ε) (b : 1-bias J V ≤ ε^2)
    (c : ‖rotTrace J V-u‖ ≤ 25*ε) :
    ‖frame (op V-scaleMatrix J u)‖ ≤ 27*ε := by
  have h : ‖frame (deviation J V)‖ ≤ 2*ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [deviation_square s]
    nlinarith only [b,sq_nonneg (bias J V-1),sq_nonneg ε]
  have d := (frame_small _).trans ((scale_difference (scalar_cases s).1 (rotTrace J V) u).trans c)
  rw [deviation,frame_sub] at h
  rw [frame_sub] at d ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h d).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Averaging a nearly scalar orbit yields one approximate scalar at scale two over the orbit length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem twist_residual (c : X*adjoint X = 1) (le : ‖X‖ ≤ 1) (V : Rot E) (H : ℕ) :
    ‖(op V-X)*twistAverage (adjoint X*op V) H‖ ≤ 2/H := by
  have l : ‖adjoint X*op V‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans le
  have r : op V-X = X*(adjoint X*op V-1) := by
    rw [mul_sub,← mul_assoc,c,one_mul,mul_one]
  rw [r,mul_assoc]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) le).trans
    (twist_error _ H l))

theorem inverse_residual (c : Commute X (op V)) (e : adjoint X*X = 1)
    (le : ‖X‖ ≤ 1) (Y : E →L[ℝ] E) :
    ‖(op V⁻¹-adjoint X)*Y‖ ≤ ‖(op V-X)*Y‖ := by
  have i : op V⁻¹*X = X*op V⁻¹ := by
    calc
      _ = op V⁻¹*(X*op V)*op V⁻¹ := by
        rw [mul_assoc,mul_assoc,← map_mul op,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [c.eq,← mul_assoc,← map_mul op,inv_mul_cancel,map_one,one_mul]
  have k : op V⁻¹-adjoint X = -(adjoint X*op V⁻¹)*(op V-X) := by
    rw [neg_mul,mul_sub,mul_assoc,mul_assoc,← map_mul op,inv_mul_cancel,map_one,mul_one,
      i,← mul_assoc,e,one_mul,neg_sub]
  rw [k,mul_assoc,neg_mul,norm_neg]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans le

theorem cosine_residual (s : ScalarList J K) (c : Commute J (op V))
    (a : J = 0 → u.im = 0) (b : ‖u‖ = 1) (Y : E →L[ℝ] E) :
    ‖(cosOp V-u.re • (1:E →L[ℝ] E))*Y‖ ≤ ‖(op V-scaleMatrix J u)*Y‖ := by
  let X := scaleMatrix J u
  have q := inverse_residual (scale_central c u) (scale_unit s a b).1
    ((scale_bound (scalar_cases s).1 _).trans_eq b) Y
  have g : cosOp V - u.re • (1:E →L[ℝ] E) =
      (2:ℝ)⁻¹ • ((op V-X)+(op V⁻¹-adjoint X)) := by
    rw [cosOp,sub_add_sub_comm,scale_symmetric s u]
    module
  rw [g,smul_mul_assoc,add_mul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  have t := norm_add_le ((op V-X)*Y) ((op V⁻¹-adjoint X)*Y)
  dsimp [X] at t ⊢
  linarith only [t,q]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The same averaging witness controls the singular values and the real spectrum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

structure FlatMean (V : Rot E) (J : E →L[ℝ] E) (H : ℕ) (ε : ℝ)
    (u : ℂ) (M : E →L[ℝ] E) : Prop where
  unit : ‖u‖ = 1
  close : ‖frame (M-1)‖ ≤ 27*ε
  residual : ‖(op V-scaleMatrix J u)*M‖ ≤ 2/H
  cosine : ‖(cosOp V-u.re • (1:E →L[ℝ] E))*M‖ ≤ 2/H

theorem FlatMean.gram (s : ScalarList J K) (p : FlatMean V J H ε u X) :
    ‖(adjoint (op V-scaleMatrix J u)*(op V-scaleMatrix J u))*X‖ ≤ 4/H := by
  rw [mul_assoc]
  have g : ‖adjoint (op V-scaleMatrix J u)‖ ≤ 2 := by
    rw [adjoint.norm_map]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op _)
      ((scale_bound (scalar_cases s).1 _).trans_eq p.unit)).trans_eq (by norm_num))
  exact (norm_mul_le _ _).trans ((mul_le_mul g p.residual (norm_nonneg _) (by norm_num)).trans_eq
    (by ring))

theorem flat_mean [Nontrivial E] (s : ScalarList J K) (c : Commute J (op V))
    (f : FlatPowers J V (2*H) ε) (pos : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) :
    ∃ (u : ℂ) (M : E →L[ℝ] E), FlatMean V J H ε u M := by
  obtain ⟨u,b,a,d⟩ := power_phase_approx s f pos nn tiny
  let M := twistAverage (adjoint (scaleMatrix J u)*op V) H
  have e := twist_residual (scale_unit s a b).2
    ((scale_bound (scalar_cases s).1 _).trans_eq b) V H
  refine ⟨u,M,b,?_,e,(cosine_residual s c a b M).trans e⟩
  refine twist_close _ pos _ ?_
  intro i hi
  rw [twist_frame s a b c]
  exact frame_scalar_approx s nn (f i (by omega)) (d i hi.le)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Very few basis vectors can have a large displacement by the averaging operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def badVectors (b : OrthonormalBasis A ℝ E) (X : E →L[ℝ] E) :=
  univ.filter fun i => 1/2 ≤ ‖(X-1) (b i)‖

theorem frame_basis [Nontrivial E] (b : OrthonormalBasis A ℝ E) (Y : E →L[ℝ] E) :
    (∑ i, ‖Y (b i)‖^2) = dR E * ‖frame Y‖^2 := by
  rw [← vec_scale,vec_square,realTr_basis b]
  apply sum_congr rfl
  intro i _
  change _ = ⟪adjoint Y (Y (b i)),b i⟫
  rw [adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem badVectors_count [Nontrivial E] (b : OrthonormalBasis A ℝ E) (X : E →L[ℝ] E) :
    ((badVectors b X).card:ℝ) ≤ 4*dR E*‖frame (X-1)‖^2 := by
  rw [mul_assoc,← frame_basis b]
  have h : ∑ _ ∈ badVectors b X, (1:ℝ)/4 ≤ ∑ i, ‖(X-1) (b i)‖^2 := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sq_nonneg _)
    intro i hi
    have u := (mem_filter.mp hi).2
    nlinarith only [u]
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem flat_bad [Nontrivial E] (p : FlatMean V J H ε u X) (b : OrthonormalBasis A ℝ E) :
    ((badVectors b X).card:ℝ) ≤ 3000 * (dR E*ε^2) := by
  refine (badVectors_count b X).trans ?_
  have a := pow_le_pow_left₀ (norm_nonneg _) p.close 2
  have v := mul_le_mul_of_nonneg_left a (dR_nonneg E)
  linarith only [v,mul_nonneg (dR_nonneg E) (sq_nonneg ε)]

omit [FiniteDimensional ℝ E] in
theorem good_axis {i : A} (good : i ∉ badVectors b X) :
    1/2 ≤ ⟪X (b i), b i⟫ := by
  have h : ‖(X-1) (b i)‖ < 1/2 := by
    exact lt_of_not_ge (fun l => good (mem_filter.mpr ⟨mem_univ i,l⟩))
  have e := real_inner_le_norm (b i) (b i-X (b i))
  rw [norm_sub_rev,inner_sub_right,real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one,one_mul,one_pow,real_inner_comm] at e
  change ‖X (b i) - b i‖ < 1/2 at h
  linarith only [e,h]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The scalar filter on a rotation and the common degree bound for all its translates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def angleBasis (U : Rot E) := (exists_diagonal (cosOp_symm U)).choose
def angleValues (U : Rot E) := (exists_diagonal (cosOp_symm U)).choose_spec.choose

theorem angle_diag (U : Rot E) : Diagonal (angleBasis U) (cosOp U) (angleValues U) :=
  (exists_diagonal (cosOp_symm U)).choose_spec.choose_spec

theorem angleValues_unit (U : Rot E) (i) : |angleValues U i| ≤ 1 :=
  cosOp_unit (angle_diag U) i

theorem angleValues_one : angleValues (1 : Rot E) = 1 := by
  ext i
  let b := angleBasis (1 : Rot E)
  have c := (angle_diag (1 : Rot E)).eval i
  rw [cosOp_one] at c
  apply smul_left_injective ℝ (b.orthonormal.ne_zero i)
  exact c.symm.trans (one_smul ℝ (b i)).symm

def angleFilter (h q : ℕ) (U : Rot E) := powerFilter h q (angleValues U)

variable {h q : ℕ}

theorem angleFilter_unit (p : 0 < q) (lim : h ≤ finrank ℝ E) (U : Rot E) :
    |angleFilter h q U| ≤ 1 :=
  filter_unit (by rwa [Fintype.card_fin]) (angleValues_unit U) p

theorem angleFilter_one (p : 0 < q) (lim : h ≤ finrank ℝ E) :
    angleFilter h q (1 : Rot E) = 1 := by
  rw [angleFilter,angleValues_one]
  exact filter_one p (by rwa [Fintype.card_fin])

theorem angleFilter_degree {I : Type} {W : Submodule ℝ (I → ℝ)}
    (f : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (lim : h ≤ finrank ℝ E) (q : ℕ) :
    (fun i => angleFilter h q (g⁻¹*f i)) ∈ W^((q-1)*finrank ℝ E*h) := by
  have p := cosine_lift f rows g _ _ fun i => angle_diag (g⁻¹*f i)
  have a := filter_degree (stdOrthonormalBasis ℝ E) _ one _ p h q (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The residual bounds each good eigenvalue separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

omit [FiniteDimensional ℝ E] in
theorem eigen_cluster (g : Diagonal b Y z) (c : ℝ) (i : A) (e : i ∉ badVectors b X) :
    |z i-c| ≤ 2*‖(Y-c • (1:E →L[ℝ] E))*X‖ := by
  let T := (Y-c • (1:E →L[ℝ] E))*X
  have a : ⟪T (b i), b i⟫ = (z i-c)*⟪X (b i), b i⟫ := by
    change ⟪Y (X (b i)) - c • X (b i), b i⟫ = _
    have f : ⟪Y (X (b i)), b i⟫ = ⟪X (b i), Y (b i)⟫ := g.symm _ _
    rw [inner_sub_left,f,g.eval,real_inner_smul_right,real_inner_smul_left,sub_mul]
  have h := abs_real_inner_le_norm (T (b i)) (b i)
  have t := T.le_opNorm (b i)
  rw [a,abs_mul,b.orthonormal.norm_eq_one,mul_one] at h
  rw [b.orthonormal.norm_eq_one,mul_one] at t
  have r := mul_le_mul_of_nonneg_left ((good_axis e).trans (le_abs_self _)) (abs_nonneg (z i-c))
  change _ ≤ 2*‖T‖
  linarith only [h,t,r]

theorem cosine_cluster (q : ℕ) (p : FlatMean (V^q) J H ε u X)
    (i) (good : i ∉ badVectors (angleBasis V) X) :
    |turnCos q (angleValues V i) - u.re| ≤ 4/H := by
  have e : Diagonal (angleBasis V) (cosOp (V^q)) (fun j => turnCos q (angleValues V j)) :=
    ⟨cosOp_symm _,cosOp_eval (angle_diag V) q⟩
  exact (eigen_cluster e u.re i good).trans
    ((mul_le_mul_of_nonneg_left p.cosine (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

theorem gram_cluster (g : Diagonal b (adjoint Y*Y) z)
    (i : A) (e : i ∉ badVectors b X) :
    z i ≤ 2*‖(adjoint Y*Y)*X‖ := by
  have h := eigen_cluster g 0 i e
  rw [sub_zero,zero_smul,sub_zero] at h
  exact (le_abs_self _).trans h

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A second moment criterion for spectral spread, uniform in the center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {A : Type} {s r : Finset A} {z : A → ℝ}
  {h q m k : ℕ} {a u : ℝ}

variable [Fintype A] {v c : ℝ}

theorem sparse_distance (z : A → ℝ) (p : 0 ≤ v)
    (second : ∑ i, (z i)^2 ≤ (Fintype.card A:ℝ)*v^2)
    (u c : ℝ) (nn : 0 ≤ u)
    (few : 512*(univ.filter fun i => u ≤ |z i-c|).card ≤ Fintype.card A) :
    ∑ i, |z i-c| ≤ (Fintype.card A:ℝ)*(u+(v+|c|)/16) := by
  let t := univ.filter fun i => u ≤ |z i-c|
  let d := (Fintype.card A:ℝ)
  have a : ∑ i ∈ t, |z i-c|^2 ≤ 2*d*(v^2+|c|^2) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => sq_nonneg _)).trans ?_
    have w := sum_le_sum (s := (univ : Finset A))
      (fun i _ => show |z i-c|^2 ≤ 2*(z i)^2 + 2*c^2 by
        rw [sq_abs]
        nlinarith [sq_nonneg (z i+c)])
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at w
    rw [sq_abs]
    unfold d
    linarith only [w,second]
  have h : (t.card:ℝ)*512 ≤ d := by
    rw [mul_comm]
    unfold d t
    exact_mod_cast few
  have e := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun i => |z i-c|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at e
  have f : ∑ i ∈ t, |z i-c| ≤ d*((v+|c|)/16) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have w : (t.card:ℝ) ≤ d/512 := by linarith
    apply e.trans
    apply (mul_le_mul w a (by positivity) (by positivity)).trans
    have q : v^2+|c|^2 ≤ (v+|c|)^2 := by nlinarith [mul_nonneg p (abs_nonneg c)]
    nlinarith only [mul_le_mul_of_nonneg_left q (sq_nonneg d)]
  have g : ∑ i, |z i-c| ≤ ∑ i, (u + if i ∈ t then |z i-c| else 0) := by
    apply sum_le_sum
    intro i _
    split_ifs with e
    · exact le_add_of_nonneg_left nn
    · have w : ¬ u ≤ |z i-c| := fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)
      simpa using (not_le.mp w).le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter] at g
  simp only [filter_mem_eq_inter,univ_inter] at g
  unfold d at f
  linarith only [g,f]

theorem many_distances [Nonempty A] (z : A → ℝ) (p : 0 < v)
    (second : ∑ i, (z i)^2 ≤ (Fintype.card A:ℝ)*v^2)
    (u c : ℝ) (nn : 0 ≤ u) (lo : 100*u ≤ v)
    (test : (Fintype.card A:ℝ) * (v/3-|c|/100) ≤ ∑ i, |z i-c|) :
    Fintype.card A < 512*(univ.filter fun i => u ≤ |z i-c|).card := by
  by_contra! f
  have e := sparse_distance z p.le second u c nn f
  have y : ∑ i, |z i| ≤ (Fintype.card A:ℝ)*v := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A)
      (fun _ => (1:ℝ)) (fun i => |z i|)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,sq_abs] at h
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left second (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]
  have g := sum_le_sum (s := (univ : Finset A)) fun i _ =>
    show |c| ≤ |z i-c|+|z i| by
      simpa [abs_sub_comm,add_comm] using abs_sub_le c (z i) 0
  rw [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib] at g
  have d : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  linarith only [e,y,g,test,mul_le_mul_of_nonneg_left lo d.le,mul_pos d p]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Testing a diagonal operator against a contraction in the complex scalar trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

omit [FiniteDimensional ℝ E] in
theorem diagonal_realTr (Y : E →L[ℝ] E) (d : ∀ i, X (b i) = z i • b i) :
    |realTr (Y*X)| ≤ ‖Y‖ * ∑ i, |z i| := by
  rw [realTr_basis b,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  change |⟪Y (X (b i)),b i⟫| ≤ _
  rw [d,map_smul,real_inner_smul_left,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have e := Y.le_opNorm (b i)
  rw [b.orthonormal.norm_eq_one,mul_one] at e ⊢
  exact e

variable [Nontrivial E]

theorem mixed_diagonal (p : ScalarList J K)
    (V : Rot E) (d : ∀ i, X (b i) = z i • b i) :
    dR E * ‖ctau J (X * op V)‖ ≤ ∑ i, |z i| := by
  let Z := X * op V
  let T := adjoint (scaleMatrix J (ctau J Z))
  have u : ‖op V * T‖ ≤ ‖ctau J Z‖ := by
    apply (norm_mul_le _ _).trans
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans ?_
    unfold T
    rw [adjoint.norm_map]
    exact scale_bound (scalar_cases p).1 _
  have e := diagonal_realTr (op V*T) d
  rw [mul_assoc,realTr_comm,mul_assoc] at e
  have y : realTr (T*Z) = dR E * ‖ctau J Z‖^2 := by
    rw [← trace_pairing,tau_eq,mul_inv_cancel_left₀ (dR_pos (E := E)).ne']
  change |realTr (T*Z)| ≤ _ at e
  rw [y] at e
  change dR E * ‖ctau J Z‖ ≤ _
  rcases eq_or_ne ‖ctau J Z‖ 0 with h|h
  · rw [h,mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have w := (le_abs_self _).trans (e.trans (mul_le_mul_of_nonneg_right u
    (sum_nonneg fun _ _ => abs_nonneg _)))
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  linarith only [w]

theorem ctau_mul_cos (p : ScalarList J K) (U : Rot E) (c : ℝ) :
    ctau J ((cosOp U - c • 1)*op U) = (1+rotTrace J (U*U))/2 - c*rotTrace J U := by
  have j : adjoint J = -J := by
    rcases (scalar_cases p).1 with e|e
    · simp [e]
    · exact e.1
  have w : op U⁻¹*op U = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  rw [sub_mul,smul_mul_assoc,one_mul,ctau_sub,cosOp,smul_mul_assoc,add_mul,w,
    ← ctau_one j]
  simp only [rotTrace,map_mul]
  apply Complex.ext
  · simp [ctau_re,map_add,map_smul,smul_eq_mul]
    ring
  · simp [ctau_im,map_add,map_smul,smul_eq_mul,mul_add]
    ring

theorem cosine_square_mean (U : Rot E) :
    ∑ i, (angleValues U i)^2 = dR E*((1+tau (op (U*U)))/2) := by
  let b := angleBasis U
  have e : tau (cosOp (U^2)) = (dR E)⁻¹ * ∑ i, (2*(angleValues U i)^2-1) := by
    rw [tau_eq,realTr_basis b]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold b
    rw [cosOp_eval (angle_diag U),real_inner_smul_left]
    simp [turnCos,(angleBasis U).orthonormal.norm_eq_one]
    ring
  rw [cosOp_trace,sq,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← div_eq_inv_mul,eq_div_iff (dR_pos (E := E)).ne'] at e
  unfold dR at *
  linarith only [e]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A large real trace away from the scalar case forces many separated real eigenvalues of the symmetric part. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable [Nontrivial E]

theorem mixed_peak {z : ℂ} {v u : ℝ} (h : ‖z‖ ≤ 1) (p : 0 < u) (lo : u ≤ v)
    (e : v^2 = (1+z.re)/2)
    (test : ‖z‖ ≤ 1/100 ∨ 1-‖z‖ ≤ u^2/4) :
    v/3 ≤ ‖(1+z)/2‖ := by
  rcases test with a|a
  · have w : v ≤ 1 := by nlinarith only [e,h,Complex.re_le_norm z]
    rw [norm_div]
    norm_num
    linarith only [w,a,show (1:ℝ) ≤ ‖1+z‖+‖z‖ by simpa using norm_sub_le (1+z) z]
  have b : ‖(1+z)/2‖^2 = v^2 - (1-‖z‖^2)/4 := by
    rw [norm_div,div_pow,e]
    norm_num
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith only [b,a,h,lo,p,mul_le_mul_of_nonneg_right lo p.le,sq_nonneg (v-u),
    sq_nonneg (1-‖z‖)]

theorem cosine_mixed_lower (p : ScalarList J K) (V : Rot E) (c : ℝ) :
    dR E * (‖(1+rotTrace J (V*V))/2‖ - |c| * bias J V) ≤
       ∑ i, |angleValues V i-c| := by
  have e (i) : (cosOp V-c • (1 : E →L[ℝ] E)) (angleBasis V i) =
      (angleValues V i-c) • angleBasis V i := by
    rw [sub_apply,(angle_diag V).eval,smul_apply,sub_smul]
    rfl
  apply le_trans _ (mixed_diagonal p V e)
  rw [ctau_mul_cos p]
  apply mul_le_mul_of_nonneg_left _ (dR_nonneg E)
  have u := norm_sub_norm_le ((1+rotTrace J (V*V))/2) (c*rotTrace J V)
  rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs] at u

theorem cosine_second (V : Rot E) :
    |tau (op V)|^2 ≤ (1+tau (op (V*V)))/2 := by
  let z := angleValues V
  have d := dR_pos (E := E)
  have y : ∑ i, z i = dR E * tau (op V) := by
    rw [← cosOp_trace V,tau_eq,mul_inv_cancel_left₀ d.ne',realTr_basis (angleBasis V)]
    refine sum_congr rfl fun i _ => ?_
    rw [(angle_diag V).eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
      (angleBasis V).orthonormal.norm_eq_one,one_pow,mul_one]
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,y] at e
  unfold z at e
  rw [cosine_square_mean,mul_pow] at e
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos d)
  unfold dR at *
  linarith only [e]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Every proposed center misses a fixed fraction of the real eigenvalues, except in the near-scalar case. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable [Nontrivial E] {u : ℝ}

theorem angles_apart (p : ScalarList J K) (pos : 0 < u)
    (tr : u ≤ |tau (op V)|) (low : bias J V ≤ 1/100)
    (square : bias J (V*V) ≤ 1/100 ∨ 1-bias J (V*V) ≤ u^2/4) (c : ℝ) :
    finrank ℝ E < 512*(univ.filter fun i => u/100 ≤ |angleValues V i-c|).card := by
  let v := √((1+tau (op (V*V)))/2)
  have e := cosine_second V
  have f : v^2 = (1+tau (op (V*V)))/2 := Real.sq_sqrt ((sq_nonneg _).trans e)
  have y : u ≤ v := tr.trans (le_of_sq_le_sq (e.trans_eq f.symm) (Real.sqrt_nonneg _))
  have h := mixed_peak (rotTrace_bound p (V*V)) pos y f square
  have : NeZero (finrank ℝ E) := ⟨(finrank_pos (R := ℝ) (M := E)).ne'⟩
  refine (Fintype.card_fin _).symm.trans_lt (many_distances (angleValues V) (pos.trans_le y) ?_ (u/100) c
    (by positivity) (by linarith) ?_)
  swap
  · rw [Fintype.card_fin]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (dR_nonneg E)) (cosine_mixed_lower p V c)
    exact sub_le_sub h (mul_le_mul_of_nonneg_left low (abs_nonneg _) |>.trans_eq (by ring))
  · rw [Fintype.card_fin,cosine_square_mean,f]
    exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
