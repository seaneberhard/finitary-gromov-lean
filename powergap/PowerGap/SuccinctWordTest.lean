/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctSymLaw

/-! The same reversible law works for all product tests of degree up to the order selected for this block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}

structure Design (ν : Law E) (Q : Submodule ℝ E) (q t i h : ℕ) (s : Finset A)
    (U : A → Rot E) (J K : E →L[ℝ] E) [FiniteDimensional ℝ E] : Prop where
  rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))
  short : ν.Short (relatives s U) (2*q)
  length : q ≤ 2^(t^2122963)
  error : q*blockTrack t i h ≤ (tower t 480925)⁻¹
  sym : Reversible ν
  moments : MomentLaw ν t Q J K
  stable : Fixed (relatives s U) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 480975)

variable [FiniteDimensional ℝ E] {q : ℕ}

theorem design [Finite A] (a : Ready big i h s U J K) :
    ∃ Q ν q, Design ν Q q t i h s U J K := by
  obtain ⟨Q,ν,q,rk,m,len,e,u,fixed⟩ := short_design a
  exact ⟨Q,symLaw ν,q,rk,sym_short (relatives_inv _ _) m,len,e,reversible_sym _,u.sym,fixed⟩

theorem Design.right (d : Design law Q q t i h s U J K) (v : Admissible Q J K V)
    {I : Type} [Fintype I] (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (z w : I → E) (n : ∀ i, ‖z i‖ ≤ 1) (m : ∀ i, ‖w i‖ ≤ 1) :
    |law.mean (fun Y => testProd z w Y⁻¹) - law.mean (fun Y => testProd z w (V*Y⁻¹))| ≤
      (tower t 480810)⁻¹ := by
  rw [d.sym (testProd z w),d.sym (fun U => testProd z w (V*U))]
  exact d.moments V v ord z w n m

theorem Design.left (d : Design law Q q t i h s U J K)
    {I : Type} [Fintype I] (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (z w : I → E) (n : ∀ i, ‖z i‖ ≤ 1) (m : ∀ i, ‖w i‖ ≤ 1)
    (v : Admissible Q J K V) :
    |law.mean (testProd z w) - law.mean (fun Y => testProd z w (V*Y))| ≤ (tower t 480810)⁻¹ :=
  d.moments V v ord z w n m

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A counterexample to the proposed strict exponent would give adjusted blocks with all the moment estimates simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E} {q : ℕ}

theorem word_central (j : Central s U J) (v : V ∈ (relatives s U)^q) :
    J*op V = op V*J := by
  induction q generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at v
    rw [v,map_one,mul_one,one_mul]
  | succ q ih =>
    rw [pow_succ] at v
    obtain ⟨X,x,Y,y,rfl⟩ := mem_mul.mp v
    rw [map_mul,← mul_assoc,ih x,mul_assoc,central_rel j y,mul_assoc]

variable [FiniteDimensional ℝ E] [Finite A]

theorem atom_word (a : Ready big i h s U J K) (d : Design law Q q t i h s U J K)
    {x : Mark E} (m : x ∈ law.atoms) :
    x.2 ∈ (relatives s U)^(2*q) := by
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^4245994)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨y,hy⟩ := ne
  have one : 1 ∈ relatives s U :=
    mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,inv_mul_cancel _⟩
  obtain ⟨len,w⟩ := mem_marks.mp (d.short m)
  exact pow_subset_pow_right one len w

theorem atom_central (a : Ready big i h s U J K) (d : Design law Q q t i h s U J K)
    {x : Mark E} (m : x ∈ law.atoms) :
    J*op x.2 = op x.2*J ∧ K*op x.2 = op x.2*K :=
  ⟨word_central a.left (atom_word a d m),word_central a.right (atom_word a d m)⟩

def DesignBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K ∧
      ∃ Q ν q, Design ν Q q t i h s B J K

theorem design_block (h : ReadyBlock t) : DesignBlock t := by
  obtain ⟨big,I,F,f,e₁,e₂,e₃,d,i,h,s,B,J,K,r⟩ := h
  exact ⟨big,I,F,f,e₁,e₂,e₃,d,i,h,s,B,J,K,r,design r⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! First-order rotations obtained by the Cayley transform of a skew contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

open ContinuousLinearMap
variable [FiniteDimensional ℝ E] {H D : E →L[ℝ] E} {s : ℝ}

structure Tangent (Q : Submodule ℝ E) (J K H : E →L[ℝ] E) : Prop where
  skew : adjoint H = -H
  bound : ‖H‖ ≤ 1
  left : J * H = H * J
  right : K * H = H * K
  kill : ∀ x ∈ Q, H x = 0

def shift (H : E →L[ℝ] E) (a : ℝ) := (1 : E →L[ℝ] E) + a • H

omit [FiniteDimensional ℝ E] in
theorem shift_apply (H : E →L[ℝ] E) (a : ℝ) (x : E) : shift H a x = x + a • H x := rfl

theorem Tangent.perp (h : Tangent Q J K H) (x : E) : ⟪x,H x⟫ = 0 := by
  have a := adjoint_inner_left H x x
  rw [h.skew,neg_apply,inner_neg_left,real_inner_comm] at a
  linarith

theorem Tangent.shift_norm (h : Tangent Q J K H) (a : ℝ) (x : E) :
    ‖shift H a x‖^2 = ‖x‖^2 + ‖a • H x‖^2 := by
  rw [shift_apply,norm_add_sq_real,real_inner_smul_right,h.perp]
  ring

theorem Tangent.lower (h : Tangent Q J K H) (a : ℝ) (x : E) : ‖x‖ ≤ ‖shift H a x‖ := by
  nlinarith [h.shift_norm a x,norm_nonneg (shift H a x),sq_nonneg ‖a • H x‖]

theorem Tangent.inj (h : Tangent Q J K H) (a : ℝ) : Function.Injective (shift H a) := by
  intro x y eq
  have g := h.lower a (x-y)
  rw [map_sub,eq,sub_self,norm_zero] at g
  exact sub_eq_zero.mp (norm_le_zero_iff.mp g)

def Tangent.equiv (h : Tangent Q J K H) (a : ℝ) :=
  LinearEquiv.ofInjectiveEndo (shift H a).toLinearMap (h.inj a)

def Tangent.cayley (h : Tangent Q J K H) (s : ℝ) : Rot E :=
  ⟨(h.equiv (-(s/2))).symm.trans (h.equiv (s/2)),by
    intro x
    obtain ⟨y,rfl⟩ := (h.equiv (-(s/2))).surjective x
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    change ‖shift H (s/2) y‖ = ‖shift H (-(s/2)) y‖
    have e : ‖shift H (s/2) y‖^2 = ‖shift H (-(s/2)) y‖^2 := by
      rw [h.shift_norm,h.shift_norm,neg_smul,norm_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e⟩

theorem Tangent.cayley_apply (h : Tangent Q J K H) (s : ℝ) (y : E) :
    h.cayley s (shift H (-(s/2)) y) = shift H (s/2) y := by
  change h.equiv (s/2) ((h.equiv (-(s/2))).symm (h.equiv (-(s/2)) y)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem shift_comm (c : D*H = H*D) (a : ℝ) (x : E) :
    D (shift H a x) = shift H a (D x) := by
  have e : D (H x) = H (D x) := congrArg (fun T : E →L[ℝ] E => T x) c
  rw [shift_apply,map_add,map_smul,e,shift_apply]

theorem Tangent.cayley_comm (h : Tangent Q J K H) (s : ℝ) (c : D*H = H*D) :
    D * op (h.cayley s) = op (h.cayley s) * D := by
  ext x
  obtain ⟨y,hy⟩ := (h.equiv (-(s/2))).surjective x
  change shift H (-(s/2)) y = x at hy
  rw [← hy]
  change D (h.cayley s (shift H _ _)) = h.cayley s (D (shift H _ _))
  rw [h.cayley_apply,shift_comm c,shift_comm c,h.cayley_apply]

theorem Tangent.admissible (h : Tangent Q J K H) (s : ℝ) : Admissible Q J K (h.cayley s) := by
  refine ⟨h.cayley_comm s h.left,h.cayley_comm s h.right,?_⟩
  intro x hx
  simpa only [shift_apply,h.kill x hx,smul_zero,add_zero] using h.cayley_apply s x

theorem Tangent.contract (h : Tangent Q J K H) (x : E) : ‖H x‖ ≤ ‖x‖ :=
  (H.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h.bound)

theorem Tangent.remainder (h : Tangent Q J K H) (s : ℝ) :
    ‖op (h.cayley s) - 1 - s • H‖ ≤ s^2 := by
  apply opNorm_le_bound _ (sq_nonneg _)
  intro x
  obtain ⟨y,hy⟩ := (h.equiv (-(s/2))).surjective x
  change shift H (-(s/2)) y = x at hy
  have b := h.lower (-(s/2)) y
  rw [hy] at b
  have e : (op (h.cayley s) - 1 - s • H) x = (s^2/2) • H (H y) := by
    change h.cayley s x - x - s • H x = _
    rw [← hy,h.cayley_apply,shift_apply,shift_apply,map_add,map_smul]
    module
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul (by nlinarith [sq_nonneg s]) ((h.contract _).trans ((h.contract _).trans b))
    (norm_nonneg _) (sq_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A dual norm for polynomials in real matrix coefficients. Multiplication adds degrees and multiplies costs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m n : ℕ} {C D δ : ℝ} {f g : Rot E → ℝ}

def OnProducts (m : ℕ) (δ : ℝ) (L : (Rot E → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ m → ∀ z w : I → E, (∀ i, ‖z i‖ ≤ 1) →
    (∀ i, ‖w i‖ ≤ 1) → |L (testProd z w)| ≤ δ

def PolyTest (m : ℕ) (C : ℝ) (f : Rot E → ℝ) : Prop :=
  ∀ (L : (Rot E → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ), 0 ≤ δ → OnProducts m δ L → |L f| ≤ C*δ

variable {L : (Rot E → ℝ) →ₗ[ℝ] ℝ}

theorem PolyTest.nonneg (p : PolyTest m C f) : 0 ≤ C := by
  have h := p 0 1 (by simp) (by intro I a b z w n r; simp)
  simpa using h

theorem PolyTest.weaken (p : PolyTest m C f) (h : m ≤ n) (k : C ≤ D) : PolyTest n D f := by
  intro L δ a b
  exact (p L δ a (fun t => b (t.trans h))).trans (mul_le_mul_of_nonneg_right k a)

theorem PolyTest.const (a : ℝ) (h : |a| ≤ C) : PolyTest m C (fun _ : Rot E => a) := by
  intro L δ d b
  have v := b (I := Empty) (by simp) (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  have w : |L (fun _ => 1)| ≤ δ := by unfold testProd at v; simpa using v
  rw [show (fun _ : Rot E => a) = a • (fun _ => (1:ℝ)) by ext; simp]
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul h w (abs_nonneg _) ((abs_nonneg _).trans h)

theorem PolyTest.coeff {z w : E} (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) :
    PolyTest 1 1 (fun U => ⟪U z,w⟫) := by
  intro L δ _ h
  have e := h (I := Unit) (by simp) (fun _ => z) (fun _ => w)
    (fun _ => a) (fun _ => b)
  unfold testProd at e
  simpa using e

def testMul (L : (Rot E → ℝ) →ₗ[ℝ] ℝ) (g : Rot E → ℝ) : (Rot E → ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (fun U => f U * g U)
  map_add' f f' := by
    rw [← map_add]
    simp only [Pi.add_apply,add_mul]
    rfl
  map_smul' a f := by
    rw [RingHom.id_apply,← map_smul]
    simp only [Pi.smul_apply,smul_mul_assoc]
    rfl

theorem OnProducts.mul {I : Type} [Fintype I] (h : OnProducts (m+n) δ L)
    (a : Fintype.card I ≤ n) (z w : I → E) (u : ∀ i, ‖z i‖ ≤ 1) (v : ∀ i, ‖w i‖ ≤ 1) :
    OnProducts m δ (testMul L (testProd z w)) := by
  intro A _ b x y r s
  have e := h (I := A ⊕ I) (by rw [Fintype.card_sum]; omega) (Sum.elim x z) (Sum.elim y w)
    (by rintro (i|i); exact r i; exact u i) (by rintro (i|i); exact s i; exact v i)
  unfold testProd at e
  simpa only [testMul,LinearMap.coe_mk,AddHom.coe_mk,testProd,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr] using e

theorem PolyTest.mul (p : PolyTest m C f) (q : PolyTest n D g) :
    PolyTest (m+n) (C*D) (fun U => f U * g U) := by
  intro L δ a b
  rw [mul_assoc]
  apply p (testMul L g) (D*δ) (mul_nonneg q.nonneg a)
  intro I _ h x y u v
  have z := q (testMul L (testProd x y)) δ a
    (OnProducts.mul (show OnProducts (n+m) δ L by rwa [add_comm]) h x y u v)
  change |L (fun U => testProd x y U * g U)| ≤ _
  simp_rw [mul_comm (testProd x y _)]
  exact z

theorem PolyTest.sub (p : PolyTest m C f) (q : PolyTest m D g) :
    PolyTest m (C+D) (fun U => f U - g U) := by
  intro L δ a b
  change |L (f-g)| ≤ _
  rw [map_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (p L δ a b) (q L δ a b))

theorem PolyTest.scale (p : PolyTest m C f) (a : ℝ) :
    PolyTest m (|a| * C) (fun U => a*f U) := by
  intro L δ u v
  change |L (a • f)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p L δ u v) (abs_nonneg _)

theorem poly_sum {I : Type} (s : Finset I) {F : I → Rot E → ℝ} (p : ∀ i ∈ s, PolyTest m C (F i)) :
    PolyTest m (s.card*C) (fun U => ∑ i ∈ s, F i U) := by
  intro L δ a b
  rw [show (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, F i by ext; simp, map_sum,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun i hi => p i hi L δ a b).trans_eq (by simp)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The real trace and the normalized real trace on continuous endomorphisms. -/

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

def dR (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : ℝ := finrank ℝ F

theorem dR_nonneg (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : 0 ≤ dR F :=
  Nat.cast_nonneg _

def realTr : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun X := LinearMap.trace ℝ E X.toLinearMap
  map_add' X Y := by
    rw [← map_add]
    rfl
  map_smul' a X := by
    rw [RingHom.id_apply,← map_smul]
    rfl

def tau : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (dR E)⁻¹ • realTr

theorem tau_eq (X : E →L[ℝ] E) : tau X = (dR E)⁻¹ * realTr X := rfl

theorem realTr_comm (X Y : E →L[ℝ] E) : realTr (X*Y) = realTr (Y*X) :=
  LinearMap.trace_mul_comm ℝ X.toLinearMap Y.toLinearMap

theorem tau_comm (X Y : E →L[ℝ] E) : tau (X*Y) = tau (Y*X) := by
  rw [tau_eq,realTr_comm,tau_eq]

theorem realTr_basis {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E) (X : E →L[ℝ] E) :
    realTr X = ∑ i, ⟪X (b i),b i⟫ := by
  change LinearMap.trace ℝ E X.toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact sum_congr rfl fun i _ => real_inner_comm _ _

variable [FiniteDimensional ℝ E]

theorem dR_one [Nontrivial E] : 1 ≤ dR E := by
  unfold dR
  exact_mod_cast finrank_pos (R := ℝ) (M := E)

theorem dR_pos [Nontrivial E] : 0 < dR E := zero_lt_one.trans_le dR_one

theorem realTr_one : realTr (1 : E →L[ℝ] E) = dR E := LinearMap.trace_one ℝ E

theorem tau_one [Nontrivial E] : tau (1 : E →L[ℝ] E) = 1 := by
  rw [tau_eq,realTr_one,inv_mul_cancel₀ dR_pos.ne']

theorem realTr_bound (X : E →L[ℝ] E) : |realTr X| ≤ dR E * ‖X‖ := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin (finrank ℝ E)) : |⟪X (b i),b i⟫| ≤ ‖X‖ := by
    refine (inner_estimate _ (b.orthonormal.1 i).le).trans ((X.le_opNorm _).trans ?_)
    rw [b.orthonormal.1,mul_one]
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp [dR])

theorem tau_bound (X : E →L[ℝ] E) : |tau X| ≤ ‖X‖ := by
  by_cases h : dR E = 0
  · simp [tau_eq,h]
  rw [tau_eq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  refine (mul_le_mul_of_nonneg_left (realTr_bound X) (inv_nonneg.mpr (dR_nonneg E))).trans ?_
  rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem tau_norm (X : E →L[ℝ] E) : ‖tau X‖ ≤ ‖X‖ := by
  rw [Real.norm_eq_abs]
  exact tau_bound _

theorem realTr_adj (X : E →L[ℝ] E) : realTr (adjoint X) = realTr X := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b,realTr_basis b]
  apply sum_congr rfl
  intro i _
  rw [adjoint_inner_left,real_inner_comm]

theorem tau_adj (X : E →L[ℝ] E) : tau (adjoint X) = tau X := by
  rw [tau_eq,realTr_adj,tau_eq]

theorem realTr_rank (x y : E) : realTr (rankOne ℝ x y) = ⟪y,x⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b,← b.sum_inner_mul_inner y x]
  apply sum_congr rfl
  intro i _
  rw [rankOne_apply,real_inner_smul_left,real_inner_comm x]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Bookkeeping of coefficients under matrix multiplication and normalized trace. -/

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

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

def MatrixTest (m : ℕ) (C : ℝ) (f : Rot E → E →L[ℝ] E) : Prop :=
  ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → PolyTest m C (fun U => ⟪f U x,y⟫)

theorem MatrixTest.nonneg (p : MatrixTest m C f) : 0 ≤ C :=
  (p 0 0 (by simp) (by simp)).nonneg

theorem MatrixTest.weaken (p : MatrixTest m C f) (l : m ≤ n) (c : C ≤ D) :
    MatrixTest n D f := fun x y hx hy => (p x y hx hy).weaken l c

theorem MatrixTest.fixed {X : E →L[ℝ] E} (h : ‖X‖ ≤ 1) :
    MatrixTest 0 1 (fun _ => X) := by
  intro x y hx hy
  exact PolyTest.const _ ((inner_estimate _ hy).trans ((X.le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans h)))

theorem test_op : MatrixTest 1 1 (op : Rot E → E →L[ℝ] E) :=
  fun _ _ hx hy => PolyTest.coeff hx hy

variable [FiniteDimensional ℝ E]

theorem MatrixTest.adj (p : MatrixTest m C f) :
    MatrixTest m C (fun U => adjoint (f U)) := by
  intro x y hx hy
  simp_rw [adjoint_inner_left,real_inner_comm _ x]
  exact p y x hy hx

theorem test_product_expansion {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)
    (X Y : E →L[ℝ] E) (x y : E) :
    ⟪(X * Y) x,y⟫ = ∑ i, ⟪X (b i),y⟫ * ⟪Y x,b i⟫ := by
  change ⟪X (Y x),y⟫ = _
  rw [← adjoint_inner_right,← b.sum_inner_mul_inner (Y x) (adjoint X y)]
  apply sum_congr rfl
  intro i _
  rw [adjoint_inner_right X,mul_comm]

theorem MatrixTest.mul (p : MatrixTest m C f) (q : MatrixTest n D g) :
    MatrixTest (m+n) (dR E*(C*D)) (fun U => f U * g U) := by
  intro x y hx hy
  let b := stdOrthonormalBasis ℝ E
  simp_rw [test_product_expansion b]
  have h := poly_sum (I := Fin (finrank ℝ E)) univ (fun i _ =>
    (p (b i) y (b.orthonormal.1 i).le hy).mul (q x (b i) hx (b.orthonormal.1 i).le))
  simpa only [card_univ,Fintype.card_fin,dR] using h

theorem MatrixTest.tr [Nontrivial E] (p : MatrixTest m C f) :
    PolyTest m C (fun U => tau (f U)) := by
  let b := stdOrthonormalBasis ℝ E
  have h := (poly_sum (I := Fin (finrank ℝ E)) univ (fun i _ =>
    p (b i) (b i) (b.orthonormal.1 i).le (b.orthonormal.1 i).le)).scale (dR E)⁻¹
  simp only [card_univ,Fintype.card_fin] at h
  simp_rw [tau_eq,realTr_basis b]
  apply h.weaken le_rfl
  change |(dR E)⁻¹| * (dR E * C) ≤ C
  rw [abs_of_pos (inv_pos.mpr dR_pos),← mul_assoc,inv_mul_cancel₀ dR_pos.ne',one_mul]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Uniform first-order estimates at a finite step in a normed algebra. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Rot E} {s C D : ℝ}

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
  {f g F G : Rot E → R}

structure Jet (V : Rot E) (s C : ℝ) (f g : Rot E → R) : Prop where
  val : ∀ U, ‖f U‖ ≤ C
  der : ∀ U, ‖g U‖ ≤ C
  rem : ∀ U, ‖f (V*U)-f U-s • g U‖ ≤ s^2*C

theorem Jet.nonneg (p : Jet V s C f g) : 0 ≤ C := (norm_nonneg _).trans (p.val 1)

theorem Jet.const {x : R} (h : ‖x‖ ≤ C) :
    Jet V s C (fun _ => x) (fun _ => 0) := by
  have d := (norm_nonneg _).trans h
  exact ⟨fun _ => h,fun _ => by simpa using d,fun _ => by simpa using mul_nonneg (sq_nonneg s) d⟩

theorem Jet.weaken (p : Jet V s C f g) (h : C ≤ D) : Jet V s D f g :=
  ⟨fun U => (p.val U).trans h,fun U => (p.der U).trans h,
    fun U => (p.rem U).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))⟩

theorem Jet.diff (p : Jet V s C f g) (a : 0 ≤ s) (b : s ≤ 1) (U : Rot E) :
    ‖f (V*U)-f U‖ ≤ 2*s*C := by
  have h := (norm_sub_le (f (V*U)-f U-s • g U) (-(s • g U)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_smul,Real.norm_of_nonneg a] at h
  refine h.trans ((add_le_add (p.rem U) (mul_le_mul_of_nonneg_left (p.der U) a)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) p.nonneg

theorem Jet.sub (p : Jet V s C f g) (q : Jet V s D F G) :
    Jet V s (C+D) (fun U => f U - F U) (fun U => g U - G U) := by
  refine ⟨fun U => (norm_sub_le _ _).trans (add_le_add (p.val U) (q.val U)),
    fun U => (norm_sub_le _ _).trans (add_le_add (p.der U) (q.der U)),?_⟩
  intro U
  rw [smul_sub,mul_add,show f (V*U)-F (V*U)-(f U-F U)-(s • g U-s • G U) =
    (f (V*U)-f U-s • g U)-(F (V*U)-F U-s • G U) by abel]
  exact (norm_sub_le _ _).trans (add_le_add (p.rem U) (q.rem U))

theorem jet_error (x x' d y y' e : R) (s : ℝ) :
    x'*y'-x*y-s • (d*y+x*e) =
      (x'-x-s • d)*y'+x*(y'-y-s • e)+s • (d*(y'-y)) := by
  simp only [smul_add,smul_sub,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
  abel

theorem Jet.mul (p : Jet V s C f g) (q : Jet V s D F G) (a : 0 ≤ s) (b : s ≤ 1) :
    Jet V s (4*(C*D)) (fun U => f U * F U) (fun U => g U * F U + f U * G U) := by
  have k := mul_nonneg p.nonneg q.nonneg
  refine ⟨fun U => (norm_mul_le _ _).trans
    ((mul_le_mul (p.val U) (q.val U) (norm_nonneg _) p.nonneg).trans (by linarith)),?_,?_⟩
  · intro U
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (p.der U) (q.val U) (norm_nonneg _) p.nonneg))
      ((norm_mul_le _ _).trans (mul_le_mul (p.val U) (q.der U) (norm_nonneg _) p.nonneg))).trans ?_)
    linarith
  intro U
  rw [jet_error]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (p.rem U) (q.val (V*U)) (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) p.nonneg)))
    ((norm_mul_le _ _).trans (mul_le_mul (p.val U) (q.rem U) (norm_nonneg _) p.nonneg))))
    (le_trans (norm_smul s _).le (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul (p.der U) (q.diff a b U) (norm_nonneg _) p.nonneg))
      (norm_nonneg _)))).trans ?_)
  rw [Real.norm_of_nonneg a]
  exact le_of_eq (by ring)

theorem jet_sum {I : Type} (a : Finset I) {x y : I → Rot E → R}
    (p : ∀ i ∈ a, Jet V s C (x i) (y i)) :
    Jet V s (a.card*C) (fun U => ∑ i ∈ a, x i U) (fun U => ∑ i ∈ a, y i U) := by
  constructor
  · intro U
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i hi => (p i hi).val U).trans_eq (by simp))
  · intro U
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i hi => (p i hi).der U).trans_eq (by simp))
  intro U
  rw [smul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => (p i hi).rem U).trans_eq ?_)
  simp only [sum_const,nsmul_eq_mul]; ring

theorem Jet.map {F : Type} [NormedRing F] [NormedAlgebra ℝ F] (p : Jet V s C f g)
    (T : R →ₗ[ℝ] F) (h : ∀ x, ‖T x‖ ≤ ‖x‖) :
    Jet V s C (fun U => T (f U)) (fun U => T (g U)) := by
  refine ⟨fun U => (h _).trans (p.val U),fun U => (h _).trans (p.der U),?_⟩
  intro U
  rw [← map_smul,← map_sub,← map_sub]
  exact (h _).trans (p.rem U)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Expectation of the derivative via a finite difference and the moment comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m n : ℕ} {C D δ : ℝ} {f g : Rot E → ℝ}

variable {law : Law E} {s : ℝ} {V : Rot E} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {t : ℕ}
set_option exponentiation.threshold 25000000

def expect (law : Law E) : (Rot E → ℝ) →ₗ[ℝ] ℝ where
  toFun := law.mean
  map_add' := law.mean_add
  map_smul' a f := by
    simp only [Law.mean,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_comm _ a]

theorem expect_eq (law : Law E) (f : Rot E → ℝ) : expect law f = law.mean f := rfl

theorem expect_bound (law : Law E) (h : ∀ U, |f U| ≤ C) : |expect law f| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (law.mean_const C).le
  apply sum_le_sum
  intro i hi
  change |law.mass i * f i.2| ≤ law.mass i*C
  rw [abs_mul,abs_of_nonneg (law.pos _ hi)]
  exact mul_le_mul_of_nonneg_left (h _) (law.pos _ hi)

def changeBy (V : Rot E) : (Rot E → ℝ) →ₗ[ℝ] (Rot E → ℝ) where
  toFun f U := f (V*U)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem MomentLaw.poly (u : MomentLaw law t Q J K) (v : Admissible Q J K V)
    (ord : m ≤ momentOrder t (finrank ℝ E)) (p : PolyTest m C f) :
    |expect law (changeBy V f) - expect law f| ≤ C*(tower t 480810)⁻¹ := by
  rw [abs_sub_comm]
  apply p (expect law - (expect law).comp (changeBy V)) _ (inv_nonneg.mpr (tower_pos _ _).le)
  intro I _ a x y l r
  exact u V v (a.trans ord) x y l r

theorem Jet.average (b : Jet V s D f g) (law : Law E) (h : 0 ≤ s) :
    s * |expect law g| ≤ |expect law (changeBy V f) - expect law f| + s^2*D := by
  have w : |expect law (changeBy V f-f-s • g)| ≤ s^2*D :=
    expect_bound law (fun U => by rw [← Real.norm_eq_abs]; exact b.rem U)
  rw [map_sub,map_sub,map_smul,smul_eq_mul] at w
  have k := abs_sub (expect law (changeBy V f)-expect law f)
    (expect law (changeBy V f)-expect law f-s*expect law g)
  rw [sub_sub_cancel,abs_mul,abs_of_nonneg h] at k
  exact k.trans (add_le_add le_rfl w)

theorem mean_shift (u : MomentLaw law t Q J K) (v : Admissible Q J K V)
    (ord : m ≤ momentOrder t (finrank ℝ E)) (p : PolyTest m C f) (b : Jet V s D f g) (h : 0 ≤ s) :
    s * |law.mean g| ≤ C*(tower t 480810)⁻¹ + s^2*D :=
  (b.average law h).trans (add_le_add (u.poly v ord p) le_rfl)

def stride (t : ℕ) := (tower t 480790)⁻¹

theorem stride_pos (t : ℕ) : 0 < stride t := inv_pos.mpr (tower_pos _ _)

theorem stride_le (t : ℕ) : stride t ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)

theorem stride_budget (big : 6000001 ≤ t) (c : C ≤ tower t 480760) (d : D ≤ tower t 480760) :
    C*(tower t 480810)⁻¹ + stride t ^2*D ≤ stride t * (tower t 480770)⁻¹ := by
  have h : (tower t 480810)⁻¹ ≤ stride t ^2 := by
    rw [stride,inv_pow]
    apply inv_anti₀ (pow_pos (tower_pos t 480790) 2)
    exact tower_raise big (by decide) (by omega)
  have e : 2 * tower t 480760 * tower t 480770 ≤ tower t 480790 := by
    have l : 2 ≤ tower t 480770 :=
      (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine le_trans ?_ (tower_raise (k := 480770) (j := 480790) (m := 3) big (by decide) (by omega))
    rw [pow_succ,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul l (tower_mono big (a := 480760) (b := 480770) (by decide))
      (tower_pos _ _).le (tower_pos _ _).le) (tower_pos _ _).le
  have a : 2 * tower t 480760 * stride t ≤ (tower t 480770)⁻¹ := by
    rw [stride,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact e
  refine (add_le_add (mul_le_mul c h (inv_nonneg.mpr (tower_pos _ _).le) (tower_pos _ _).le)
    (mul_le_mul_of_nonneg_left d (sq_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (stride_pos _).le)
  exact le_of_eq (by ring)

theorem integral_derivative (big : 6000001 ≤ t) (u : MomentLaw law t Q J K)
    (v : Admissible Q J K V) (ord : m ≤ momentOrder t (finrank ℝ E)) (p : PolyTest m C f)
    (b : Jet V (stride t) D f g) (c : C ≤ tower t 480760) (d : D ≤ tower t 480760) :
    |law.mean g| ≤ (tower t 480770)⁻¹ :=
  le_of_mul_le_mul_left ((mean_shift u v ord p b (stride_pos _).le).trans
    (stride_budget big c d)) (stride_pos _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Joint bounds on the degree, coefficient cost and first-order error of a matrix word. -/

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

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

def wordBudget (t m : ℕ) := (tower t 4)^m

theorem wordBudget_mono (t : ℕ) (l : m ≤ n) : wordBudget t m ≤ wordBudget t n :=
  pow_le_pow_right₀ (tower_one _ _) l

theorem wordBudget_one (t m : ℕ) : 1 ≤ wordBudget t m := one_le_pow₀ (tower_one _ _)

theorem wordBudget_pos (t m : ℕ) : 0 < wordBudget t m := zero_lt_one.trans_le (wordBudget_one _ _)

theorem wordBudget_prod (m n : ℕ) (a : C ≤ tower t 4) :
    C * (wordBudget t m * wordBudget t n) ≤ wordBudget t (m+n+1) := by
  unfold wordBudget
  rw [← pow_add,pow_succ']
  exact mul_le_mul_of_nonneg_right a (pow_nonneg (tower_pos _ _).le _)

theorem four_cost (big : 6000001 ≤ t) : 4 ≤ tower t 4 :=
  (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big _ (by decide))

structure RealWord (V : Rot E) (t m : ℕ) (u v : Rot E → ℝ) : Prop where
  test : PolyTest m (wordBudget t m) u
  jet : Jet V (stride t) (wordBudget t m) u v

structure MatrixWord (V : Rot E) (t m : ℕ) (f F : Rot E → E →L[ℝ] E) : Prop where
  test : MatrixTest m (wordBudget t m) f
  jet : Jet V (stride t) (wordBudget t m) f F

theorem MatrixWord.weaken (p : MatrixWord V t m f F) (h : m ≤ n) : MatrixWord V t n f F :=
  ⟨p.test.weaken h (wordBudget_mono _ h),p.jet.weaken (wordBudget_mono _ h)⟩

theorem MatrixWord.fixed {X : E →L[ℝ] E} (h : ‖X‖ ≤ 1) :
    MatrixWord V t 0 (fun _ => X) (fun _ => 0) := by
  refine ⟨(MatrixTest.fixed h).weaken le_rfl (wordBudget_one _ _),Jet.const ?_⟩
  exact h.trans (wordBudget_one _ _)

variable [FiniteDimensional ℝ E]

theorem MatrixWord.fixed_mul {X : E →L[ℝ] E} (h : ‖X‖ ≤ 1) (p : MatrixWord V t m f F) :
    MatrixWord V t m (fun U => X*f U) (fun U => X*F U) := by
  constructor
  · intro x y hx hy
    have h' : ‖adjoint X y‖ ≤ 1 := by
      refine ((adjoint X).le_opNorm _).trans ?_
      rw [adjoint.norm_map]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans h
    exact (show (fun U => ⟪(X*f U) x,y⟫) = (fun U => ⟪f U x,adjoint X y⟫) from
      funext fun U => (adjoint_inner_right X (f U x) y).symm) ▸ p.test x (adjoint X y) hx h'
  have c (Y : E →L[ℝ] E) : ‖X*Y‖ ≤ ‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  refine ⟨fun U => (c _).trans (p.jet.val U),fun U => (c _).trans (p.jet.der U),?_⟩
  intro U
  rw [← mul_smul_comm,← mul_sub,← mul_sub]
  exact (c _).trans (p.jet.rem U)

theorem MatrixWord.mul (p : MatrixWord V t m f F) (q : MatrixWord V t n g G)
    (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001) :
    MatrixWord V t (m+n+1) (fun U => f U*g U) (fun U => F U*g U+f U*G U) :=
  ⟨(p.test.mul q.test).weaken (Nat.le_succ _) (wordBudget_prod _ _
     (strong_dim big dim _ (by decide))),
    (p.jet.mul q.jet (stride_pos _).le (stride_le _)).weaken
     (wordBudget_prod _ _ (four_cost big))⟩

theorem MatrixWord.tr [Nontrivial E] (p : MatrixWord V t m f F) :
    RealWord V t m (fun U => tau (f U)) (fun U => tau (F U)) :=
  ⟨p.test.tr,p.jet.map tau tau_norm⟩

omit [FiniteDimensional ℝ E] in
theorem RealWord.weaken (p : RealWord V t m u v) (l : m ≤ n) : RealWord V t n u v :=
  ⟨p.test.weaken l (wordBudget_mono _ l),p.jet.weaken (wordBudget_mono _ l)⟩

section
omit [FiniteDimensional ℝ E]
variable {w z : Rot E → ℝ}

theorem RealWord.mul (p : RealWord V t m u v) (q : RealWord V t n w z) (big : 6000001 ≤ t) :
    RealWord V t (m+n+1) (fun U => u U*w U) (fun U => v U*w U+u U*z U) := by
  refine ⟨(p.test.mul q.test).weaken (Nat.le_succ _) ?_,
    (p.jet.mul q.jet (stride_pos _).le (stride_le _)).weaken
      (wordBudget_prod _ _ (four_cost big))⟩
  unfold wordBudget
  rw [← pow_add]
  exact wordBudget_mono _ (Nat.le_succ _)

theorem RealWord.sub (p : RealWord V t m u v) (q : RealWord V t m w z) (big : 6000001 ≤ t) :
    RealWord V t (m+1) (fun U => u U-w U) (fun U => v U-z U) := by
  have e : wordBudget t m + wordBudget t m ≤ wordBudget t (m+1) := by
    rw [← two_mul,wordBudget,wordBudget,pow_succ']
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 4).trans (four_cost big))
      (wordBudget_pos _ _).le
  exact ⟨(p.test.sub q.test).weaken (Nat.le_succ _) e,(p.jet.sub q.jet).weaken e⟩

theorem real_word_sum {I : Type} (a : Finset I) {x y : I → Rot E → ℝ}
    (p : ∀ i ∈ a, RealWord V t m (x i) (y i)) (c : (a.card:ℝ) ≤ tower t 4) :
    RealWord V t (m+1) (fun U => ∑ i ∈ a, x i U) (fun U => ∑ i ∈ a, y i U) := by
  have e : a.card * wordBudget t m ≤ wordBudget t (m+1) := by
    rw [wordBudget,wordBudget,pow_succ']
    exact mul_le_mul_of_nonneg_right c (wordBudget_pos _ _).le
  exact ⟨(poly_sum a (fun i hi => (p i hi).test)).weaken (Nat.le_succ _) e,
    (jet_sum a (fun i hi => (p i hi).jet)).weaken e⟩

theorem RealWord.mean {law : Law E} {J K : E →L[ℝ] E} {Q : Submodule ℝ E}
    (p : RealWord V t m u v) (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : Admissible Q J K V) (l : m ≤ momentOrder t (finrank ℝ E)) :
    |law.mean v| ≤ (tower t 480770)⁻¹ := by
  have e : wordBudget t m ≤ tower t 480760 := tensor_power big (l.trans (moment_order_le big _)) (by decide)
  exact integral_derivative big h s l p.test p.jet e e
end
end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
