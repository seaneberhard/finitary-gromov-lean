/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import PowerGap.IntervalPilotRealPhase
public import PowerGap.IntervalPilotRectangularFactors
public import PowerGap.PilotPrelude

/-! The directions of nearly scalar powers give a phase path. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Real and complex scalar actions at a unit phase. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Twisting by the chosen scalar makes the initial powers close to the identity in normalized mean square. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Dimension accounting for products of spaces of scalar functions. -/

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
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable {V W : Submodule ℝ (I → ℝ)} {m n : ℕ}

def HasList (V : Submodule ℝ (I → ℝ)) (m : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (u : A → I → ℝ),
    V = Submodule.span ℝ (Set.range u) ∧ Fintype.card A ≤ m

theorem HasList.bound (l : HasList V n) : finrank ℝ V ≤ n := by
  obtain ⟨A,_,u,rfl,h⟩ := l
  exact (finrank_range_le_card u).trans h

theorem HasList.mul (v : HasList V m) (w : HasList W n) :
    HasList (V*W) (m*n) := by
  obtain ⟨A,_,u,rfl,h⟩ := v
  obtain ⟨B,_,t,rfl,k⟩ := w
  refine ⟨A × B, inferInstance, fun x => u x.1 * t x.2, ?_, by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul h k⟩
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem HasList.pow (v : HasList V m) (k : ℕ) :
    HasList (V^k) (m^k) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,?_,by simp⟩
    rw [pow_zero,Submodule.one_eq_span]
    simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul v

theorem list_of_finrank [Fintype I] (V : Submodule ℝ (I → ℝ)) :
    HasList V (finrank ℝ V) := by
  let b := finBasis ℝ V
  refine ⟨Fin (finrank ℝ V),inferInstance,fun i => (b i).val,?_,by simp⟩
  have q := congrArg (Submodule.map V.subtype) b.span_eq
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,
    ← Set.range_comp] at q
  exact q.symm

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A determinant of size k multiplies the degree budget by k. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I A R : Type} [CommRing R] [Algebra ℝ R]
  {W : Submodule ℝ R}

theorem row_prod {s : Finset A} {f : A → R} (h : ∀ i ∈ s, f i ∈ W) :
    ∏ i ∈ s, f i ∈ W ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
    exact Submodule.mul_mem_mul (h _ (mem_insert_self _ _))
      (ih (fun i hi => h _ (mem_insert_of_mem hi)))

variable [Fintype A]

theorem row_det [DecidableEq A] (M : Matrix A A R) (h : ∀ i j, M i j ∈ W) :
    M.det ∈ W ^ Fintype.card A := by
  rw [Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  have u : ∏ i, M (σ i) i ∈ W ^ Fintype.card A := by
    rw [← card_univ]
    exact row_prod fun i _ => h _ _
  exact (W^Fintype.card A).toAddSubgroup.zsmul_mem u (Equiv.Perm.sign σ : ℤ)

omit [Algebra ℝ R] in
theorem eval_det [DecidableEq A] (M : Matrix A A (I → R)) (i : I) :
    M.det i = (Matrix.of fun j k => M j k i).det := by
  exact (RingHom.map_det (Pi.evalRingHom _ i) M)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Entrywise polynomial constraints lifted to moving orthonormal eigenbases. -/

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
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable {b : OrthonormalBasis A ℝ E}

def specOp (b : OrthonormalBasis A ℝ E) (z : A → ℝ) : E →L[ℝ] E :=
  ∑ i, z i • InnerProductSpace.rankOne ℝ (b i) (b i)

theorem specOp_apply (z : A → ℝ) (i : A) :
    specOp b z (b i) = z i • b i := by
  simp [specOp,_root_.sum_apply,smul_apply,rankOne_apply,
    orthonormal_iff_ite.mp b.orthonormal,ite_smul]

theorem specOp_ext {T : E →L[ℝ] E} {z : A → ℝ}
    (h : ∀ i, T (b i) = z i • b i) : specOp b z = T := by
  apply ContinuousLinearMap.coe_injective
  exact b.toBasis.ext fun i => (specOp_apply z i).trans (h i).symm

theorem specOp_mul (z w : A → ℝ) :
    specOp b (z*w) = specOp b z * specOp b w := by
  apply specOp_ext
  intro i
  change specOp b z (specOp b w (b i)) = _
  rw [specOp_apply,map_smul,specOp_apply,smul_smul,mul_comm]
  rfl

theorem specOp_one : specOp b 1 = 1 := by
  apply specOp_ext
  intro i
  simp

def liftRows (b : I → OrthonormalBasis A ℝ E) (W : Submodule ℝ (I → ℝ)) :
    Submodule ℝ (I → A → ℝ) where
  carrier := {z | ∀ x y : E, (fun i => ⟪specOp (b i) (z i) x,y⟫) ∈ W}
  add_mem' := by
    intro z w hz hw x y
    have e (i : I) : specOp (b i) ((z+w) i) = specOp (b i) (z i)+specOp (b i) (w i) := by
      apply specOp_ext
      intro j
      simp only [add_apply,specOp_apply,← add_smul,Pi.add_apply]
    simp_rw [e,add_apply,inner_add_left]
    exact W.add_mem (hz x y) (hw x y)
  zero_mem' := by
    intro x y
    simp [specOp]
    exact W.zero_mem
  smul_mem' := by
    intro r z hz x y
    have e (i : I) : specOp (b i) ((r • z) i) = r • specOp (b i) (z i) := by
      apply specOp_ext
      intro j
      simp only [smul_apply,specOp_apply,smul_smul,Pi.smul_apply,smul_eq_mul]
    simp_rw [e,smul_apply,real_inner_smul_left]
    exact W.smul_mem r (hz x y)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Products and powers of spaces in moving coordinates, charged in the fixed coordinates. -/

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
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable (b : I → OrthonormalBasis A ℝ E) {V : Submodule ℝ (I → ℝ)}

theorem liftRows_mono (h : V ≤ W) : liftRows b V ≤ liftRows b W :=
  fun _ u x y => h (u x y)

theorem liftRows_one (h : (1 : I → ℝ) ∈ W) :
    (1 : I → A → ℝ) ∈ liftRows b W := by
  intro x y
  simp only [Pi.one_apply,specOp_one]
  convert W.smul_mem ⟪x,y⟫ h using 1
  ext
  simp

theorem liftRows_scalar {a : I → ℝ} (h : a ∈ W) :
    (fun i _ => a i) ∈ liftRows b W := by
  intro x y
  have e (i : I) : specOp (b i) (fun _ => a i) = a i • (1 : E →L[ℝ] E) := by
    apply specOp_ext
    simp
  simp_rw [e,smul_apply,real_inner_smul_left]
  convert W.smul_mem ⟪x,y⟫ h using 1
  ext
  simp [mul_comm]

variable [FiniteDimensional ℝ E]

theorem liftRows_mul : liftRows b V * liftRows b W ≤ liftRows b (V*W) := by
  refine Submodule.mul_le.mpr ?_
  intro z hz w hw x y
  let c := stdOrthonormalBasis ℝ E
  have e (i : I) :
      ⟪specOp (b i) ((z*w) i) x,y⟫ =
        ∑ j, ⟪specOp (b i) (z i) (c j),y⟫ * ⟪specOp (b i) (w i) x,c j⟫ := by
    rw [Pi.mul_apply,specOp_mul]
    change ⟪specOp (b i) (z i) (specOp (b i) (w i) x),y⟫ = _
    conv_lhs => rw [← c.sum_repr' (specOp (b i) (w i) x)]
    rw [map_sum,sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,real_inner_smul_left,real_inner_comm (c j),mul_comm]
  simp_rw [e]
  let u (j : Fin (finrank ℝ E)) (i : I) := ⟪specOp (b i) (z i) (c j),y⟫
  let v (j : Fin (finrank ℝ E)) (i : I) := ⟪specOp (b i) (w i) x,c j⟫
  have h : ∑ j, u j * v j ∈ V*W :=
    Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul (hz (c j) y) (hw x (c j))
  convert h using 1
  ext
  simp [Finset.sum_apply,u,v]

theorem liftRows_pow (n : ℕ) : liftRows b W ^ n ≤ liftRows b (W^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Submodule.one_le]
    exact liftRows_one b (Submodule.one_le.mp le_rfl)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (liftRows_mul b)
    exact Submodule.mul_le.mpr fun _ f _ g => Submodule.mul_mem_mul (ih f) g

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! In a fixed basis the elementary symmetric function of the eigenvalues is a sum of principal minors. -/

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
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] [DecidableEq A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable (b c : OrthonormalBasis A ℝ E) (z : A → ℝ)

def specMatrix : Matrix A A ℝ :=
  Matrix.of fun j k => ⟪specOp b z (c k),c j⟫

theorem specMatrix_toMatrix : specMatrix b c z =
    LinearMap.toMatrix c.toBasis c.toBasis (specOp b z).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix_apply,c.coe_toBasis_repr_apply,c.repr_apply_apply,
    c.coe_toBasis,coe_coe,real_inner_comm]
  rfl

theorem specMatrix_diagonal : specMatrix b b z = Matrix.diagonal z := by
  ext i j
  rw [specMatrix,Matrix.of_apply,specOp_apply,real_inner_smul_left,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases e : i = j
  · subst j
    simp
  · simp [e,Ne.symm e]

theorem specMatrix_det : (specMatrix b c z).det = ∏ j, z j := by
  calc
    _ = (specMatrix b b z).det := by
      rw [specMatrix_toMatrix,specMatrix_toMatrix,LinearMap.det_toMatrix,LinearMap.det_toMatrix]
    _ = _ := by rw [specMatrix_diagonal,Matrix.det_diagonal]

def minorSum (M : Matrix A A ℝ) (h : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset A).powersetCard h, (M.submatrix (Subtype.val : s → A)
    (Subtype.val : s → A)).det

def elemSum (z : A → ℝ) (h : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset A).powersetCard h, ∏ i ∈ s, z i

theorem specMatrix_minor [FiniteDimensional ℝ E] {h : ℕ} (lim : h ≤ Fintype.card A) :
    minorSum (specMatrix b c z) h = elemSum z h := by
  have e : (specMatrix b c z).charpoly = (specMatrix b b z).charpoly := by
    rw [specMatrix_toMatrix,specMatrix_toMatrix,LinearMap.charpoly_toMatrix,
      LinearMap.charpoly_toMatrix]
  have p := congrArg (fun f : Polynomial ℝ => f.coeff (Fintype.card A - h)) e
  rw [Matrix.charpoly_coeff_eq_sum_minors _ h lim,
    Matrix.charpoly_coeff_eq_sum_minors _ h lim] at p
  have y : minorSum (specMatrix b c z) h = minorSum (specMatrix b b z) h :=
    mul_left_cancel₀ (by simp : (-1:ℝ)^h ≠ 0) p
  rw [y,specMatrix_diagonal,minorSum,elemSum]
  refine sum_congr rfl fun s _ => ?_
  have u : (Matrix.diagonal z).submatrix (Subtype.val : s → A)
       (Subtype.val : s → A) = Matrix.diagonal (fun i : s => z i) := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [u,Matrix.det_diagonal]
  exact Finset.prod_attach s z

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The degree of the order-h elementary symmetric sum costs h times the degree of the input. -/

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
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

theorem elem_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (z : I → A → ℝ) {h : ℕ}
    (lim : h ≤ Fintype.card A) (mem : z ∈ liftRows b W) :
    (fun i => elemSum (z i) h) ∈ W ^ h := by
  classical
  let M (i : I) := specMatrix (b i) c (z i)
  let det (s : Finset A) (i : I) :=
    ((M i).submatrix (Subtype.val : s → A) (Subtype.val : s → A)).det
  have e : (fun i => elemSum (z i) h) =
      ∑ s ∈ (univ : Finset A).powersetCard h, det s := by
    ext i
    rw [Finset.sum_apply,← specMatrix_minor (b i) c _ lim]
    rfl
  rw [e]
  apply Submodule.sum_mem
  intro s hs
  let N : Matrix s s (I → ℝ) := Matrix.of fun j k i => M i j k
  have q : N.det ∈ W ^ Fintype.card s :=
    row_det N fun j k => mem (c k) (c j)
  rw [Fintype.card_coe,(mem_powersetCard.mp hs).2] at q
  have r : det s = N.det := by
    ext i
    rw [eval_det]
    rfl
  exact r.symm ▸ q

theorem double_det_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (g : I → A → A → ℝ)
    (mem : ∀ x y : E,
      (fun i j => ⟪specOp (b i) (g i j) x,y⟫) ∈ liftRows b W) :
    (fun i j => ∏ k, g i j k) ∈ liftRows b (W ^ Fintype.card A) := by
  classical
  let M : Matrix A A (I → A → ℝ) :=
    Matrix.of fun k l i j => specMatrix (b i) c (g i j) k l
  have q : M.det ∈ (liftRows b W) ^ Fintype.card A :=
    row_det M fun k l => mem (c l) (c k)
  have e : M.det = fun i j => ∏ k, g i j k := by
    ext i j
    rw [eval_det,eval_det,← specMatrix_det (b i) c (g i j)]
    rfl
  rw [← e]
  exact liftRows_pow b _ q

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A polynomial divided difference of the Chebyshev recurrence, including equal arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {k n : ℕ} {x y : ℝ}

def turnCos : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*turnCos (n+1) x - turnCos n x

def turnSlope : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 1
  | n+2, x, y => 2*x*turnSlope (n+1) x y - turnSlope n x y + 2*turnCos (n+1) y

theorem turnSlope_eq (n : ℕ) (x y : ℝ) :
    (x-y)*turnSlope n x y = turnCos n x-turnCos n y := by
  induction n using Nat.twoStepInduction with
  | zero => simp [turnSlope,turnCos]
  | one => simp [turnSlope,turnCos]
  | more n u v =>
    rw [turnSlope,turnCos,turnCos]
    linear_combination 2*x*v-u

theorem turnCos_one (n : ℕ) : turnCos n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n u v => rw [turnCos,u,v]; norm_num

theorem turnSlope_one (n : ℕ) : turnSlope n 1 1 = (n:ℝ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [turnSlope]
  | one => simp [turnSlope]
  | more n u v =>
    rw [turnSlope,u,v,turnCos_one]
    push_cast
    ring

theorem turnCos_energy (n : ℕ) (x : ℝ) :
    (turnCos (n+1) x-x*turnCos n x)^2 + (1-x^2)*(turnCos n x)^2 = 1-x^2 := by
  induction n with
  | zero => simp [turnCos]
  | succ n ih =>
    rw [turnCos]
    linear_combination ih

theorem turnCos_le (n : ℕ) (a : |x| ≤ 1) : |turnCos n x| ≤ 1 := by
  have b : x^2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have e := turnCos_energy n x
  rcases b.eq_or_lt with h|h
  · clear e
    induction n with
    | zero => simp [turnCos]
    | succ n ih =>
      have q := turnCos_energy n x
      rw [h,sub_self,zero_mul,add_zero,sq_eq_zero_iff,sub_eq_zero] at q
      rw [q,abs_mul]
      exact (mul_le_mul_of_nonneg_left ih (abs_nonneg x)).trans (by simpa using a)
  · have z : (turnCos n x)^2 ≤ 1 :=
      le_of_mul_le_mul_left (by nlinarith only [e,sq_nonneg (turnCos (n+1) x-x*turnCos n x)]) (sub_pos.mpr h)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A recurrence in moving coordinates costs at most one additional degree per step. -/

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
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

omit [Fintype A] in
theorem row_power_mono (unit : (1 : I → ℝ) ∈ W) (h : m ≤ n) :
    W ^ m ≤ W ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  intro x hx
  simpa only [one_pow,mul_one] using Submodule.mul_mem_mul hx (W.pow_mem_pow unit k)

variable (b : I → OrthonormalBasis A ℝ E)

theorem liftRows_mult [FiniteDimensional ℝ E] {z w : I → A → ℝ}
    (a : z ∈ liftRows b (W^m)) (p : w ∈ liftRows b (W^n)) :
    z*w ∈ liftRows b (W^(m+n)) := by
  rw [pow_add]
  exact liftRows_mul b (Submodule.mul_mem_mul a p)

theorem liftRows_step [FiniteDimensional ℝ E] {z w : I → A → ℝ}
    (a : z ∈ liftRows b W) (p : w ∈ liftRows b (W^n)) :
    z*w ∈ liftRows b (W^(n+1)) := by
  rw [pow_succ']
  exact liftRows_mul b (Submodule.mul_mem_mul a p)

theorem turnCos_degree [FiniteDimensional ℝ E] (unit : (1 : I → ℝ) ∈ W)
    (z : I → A → ℝ) (p : z ∈ liftRows b W) (k : ℕ) :
    (fun i j => turnCos k (z i j)) ∈ liftRows b (W^k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    exact liftRows_one b (Submodule.one_le.mp le_rfl)
  | one =>
    rw [pow_one]
    exact p
  | more k u v =>
    have q := liftRows_step b p v
    have r := liftRows_mono b (row_power_mono unit (show k ≤ k+2 by omega)) u
    have w := (liftRows b (W^(k+2))).sub_mem ((liftRows b (W^(k+2))).smul_mem (2:ℝ) q) r
    convert w using 1
    ext i j
    simp only [turnCos,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A stable energy bound for the divided difference on the whole square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {k n : ℕ} {x y : ℝ}

theorem slope_step (x u v t w : ℝ) (a : |x| ≤ 1) (b : |t| ≤ 1) (p : 0 ≤ w)
    (h : (v-x*u)^2+(1-x^2)*u^2 ≤ w^2) :
    ((2*x*v-u+2*t)-x*v)^2 + (1-x^2)*v^2 ≤ (w+2)^2 := by
  have xx : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  have e : (x*v-u)^2+(1-x^2)*v^2 ≤ w^2 := by linear_combination h
  have f : |x*v-u| ≤ w := by
    rw [← sq_le_sq₀ (abs_nonneg _) p,sq_abs]
    exact (le_add_of_nonneg_right (mul_nonneg xx (sq_nonneg v))).trans e
  have g : (x*v-u)*t ≤ w :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul f b (abs_nonneg _) p)
  have k : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  linear_combination e + 4*g + 4*k

theorem turnSlope_energy (n : ℕ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    (turnSlope (n+1) x y - x*turnSlope n x y)^2 +
      (1-x^2)*(turnSlope n x y)^2 ≤ (2*(n:ℝ)+1)^2 := by
  induction n with
  | zero => simp [turnSlope]
  | succ n ih =>
    rw [turnSlope]
    push_cast
    rw [show 2*((n:ℝ)+1)+1 = (2*(n:ℝ)+1)+2 by ring]
    exact slope_step _ _ _ _ _ a (turnCos_le _ b) (by positivity) ih

theorem turnSlope_le (n : ℕ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |turnSlope n x y| ≤ (n:ℝ)^2 := by
  induction n with
  | zero => simp [turnSlope]
  | succ n ih =>
    have xx : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have z : |turnSlope (n+1) x y-x*turnSlope n x y| ≤ 2*(n:ℝ)+1 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
      exact (le_add_of_nonneg_right (mul_nonneg xx (sq_nonneg _))).trans (turnSlope_energy n a b)
    have u := abs_sub_abs_le_abs_sub (turnSlope (n+1) x y) (x*turnSlope n x y)
    rw [abs_mul] at u
    have v := mul_le_mul a ih (abs_nonneg _) (by norm_num)
    push_cast
    linarith only [z,u,v]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The divided difference acts in two slots. Multiplication by the first variable and the degree bound on the second give total degree at most q minus one. -/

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
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

theorem slope_entry_rec (b : OrthonormalBasis A ℝ E) (z : A → ℝ) (v : ℝ)
    (k : ℕ) (x y : E) :
    ⟪specOp b (fun l => turnSlope (k+2) v (z l)) x,y⟫ =
    2*v*⟪specOp b (fun l => turnSlope (k+1) v (z l)) x,y⟫ -
      ⟪specOp b (fun l => turnSlope k v (z l)) x,y⟫ +
      2*⟪specOp b (fun l => turnCos (k+1) (z l)) x,y⟫ := by
  have e : specOp b (fun l => turnSlope (k+2) v (z l)) =
      (2*v) • specOp b (fun l => turnSlope (k+1) v (z l)) -
      specOp b (fun l => turnSlope k v (z l)) +
      (2:ℝ) • specOp b (fun l => turnCos (k+1) (z l)) := by
    apply specOp_ext
    intro i
    simp only [add_apply,sub_apply,smul_apply,specOp_apply,turnSlope,smul_smul,
      sub_smul,add_smul]
  rw [e,add_apply,sub_apply,smul_apply,smul_apply,inner_add_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left]

theorem turnSlope_degree [FiniteDimensional ℝ E] (b : I → OrthonormalBasis A ℝ E)
    (unit : (1 : I → ℝ) ∈ W) (z : I → A → ℝ) (p : z ∈ liftRows b W)
    (k : ℕ) (x y : E) :
    (fun i j => ⟪specOp (b i) (fun l => turnSlope k (z i j) (z i l)) x,y⟫)
      ∈ liftRows b (W^(k-1)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [turnSlope,specOp]
    exact Submodule.zero_mem _
  | one =>
    have e (i : I) (j : A) :
        specOp (b i) (fun l => turnSlope 1 (z i j) (z i l)) = 1 :=
      specOp_one
    simp_rw [e]
    have q := liftRows_one b (Submodule.one_le.mp le_rfl :
      (1 : I → ℝ) ∈ (1 : Submodule ℝ (I → ℝ)))
    rw [Nat.sub_self,pow_zero]
    convert (liftRows b 1).smul_mem ⟪x,y⟫ q using 1
    ext
    simp
  | more k u v =>
    rw [Nat.add_sub_cancel] at v
    have q := liftRows_step b p v
    have r := liftRows_mono b (row_power_mono unit (show k-1 ≤ k+1 by omega)) u
    have h := liftRows_scalar b ((turnCos_degree b unit z p (k+1)) x y)
    let V := liftRows b (W^(k+1))
    have w := V.add_mem (V.sub_mem (V.smul_mem (2:ℝ) q) r) (V.smul_mem (2:ℝ) h)
    rw [show k+2-1=k+1 by omega]
    convert w using 1
    ext i j
    simp only [slope_entry_rec,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A normalized determinant polynomial at a prescribed power. Its degree is at most h times d times (q minus one), also in moving eigenbases. -/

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
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

def anglePeak (q : ℕ) (x y : ℝ) : ℝ := ((q:ℝ)^2)⁻¹ * turnSlope q x y

def peakRow (q : ℕ) (z : A → ℝ) (i : A) : ℝ := ∏ j, anglePeak q (z i) (z j)

def powerFilter (h q : ℕ) (z : A → ℝ) : ℝ :=
  ((Fintype.card A).choose h : ℝ)⁻¹ * elemSum (peakRow q z) h

theorem peak_degree [FiniteDimensional ℝ E] (b : I → OrthonormalBasis A ℝ E)
    (unit : (1 : I → ℝ) ∈ W) (z : I → A → ℝ) (p : z ∈ liftRows b W)
    (q : ℕ) (x y : E) :
    (fun i j => ⟪specOp (b i) (fun l => anglePeak q (z i j) (z i l)) x,y⟫)
      ∈ liftRows b (W^(q-1)) := by
  have e (i : I) (j : A) :
      specOp (b i) (fun l => anglePeak q (z i j) (z i l)) =
      ((q:ℝ)^2)⁻¹ • specOp (b i) (fun l => turnSlope q (z i j) (z i l)) := by
    apply specOp_ext
    intro k
    rw [smul_apply,specOp_apply,smul_smul,anglePeak]
  simp_rw [e,smul_apply,real_inner_smul_left]
  exact Submodule.smul_mem _ _ (turnSlope_degree b unit z p q x y)

theorem filter_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (unit : (1 : I → ℝ) ∈ W)
    (z : I → A → ℝ) (p : z ∈ liftRows b W) (h q : ℕ) (lim : h ≤ Fintype.card A) :
    (fun i => powerFilter h q (z i)) ∈ W ^ ((q-1)*Fintype.card A*h) := by
  have e := double_det_degree c b (fun i j l => anglePeak q (z i j) (z i l)) (peak_degree b unit z p q)
  rw [pow_mul,pow_mul]
  exact Submodule.smul_mem _ _ (elem_degree c b (fun i => peakRow q (z i)) lim e)

omit [Fintype A] in
theorem peak_le {q : ℕ} (pos : 0 < q) {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |anglePeak q x y| ≤ 1 := by
  rw [anglePeak,abs_mul,abs_of_pos (by positivity : 0 < ((q:ℝ)^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (turnSlope_le q a b) (by positivity)).trans
    (inv_mul_cancel₀ (by positivity)).le

omit [Fintype A] in
theorem peak_one {q : ℕ} (pos : 0 < q) : anglePeak q 1 1 = 1 := by
  rw [anglePeak,turnSlope_one,inv_mul_cancel₀ (by positivity)]

theorem filter_one {q h : ℕ} (pos : 0 < q) (lim : h ≤ Fintype.card A) :
    powerFilter h q (1 : A → ℝ) = 1 := by
  have d : (0:ℝ) < (Fintype.card A).choose h := by
    exact_mod_cast Nat.choose_pos lim
  simp only [powerFilter,elemSum,peakRow,Pi.one_apply,peak_one pos,prod_const_one,
    sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ d.ne']

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
