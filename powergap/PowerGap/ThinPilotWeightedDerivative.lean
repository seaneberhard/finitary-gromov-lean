/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ThinPilotMaxPower
public import PowerGap.ThinPilotRootAverage

/-! Maximizing a clipped fourth power compensates for the square root of each common divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M B I : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

set_option exponentiation.threshold 25000000

theorem fourth_trace (big : 6000001 ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : t^(2*(2*B-I)+3) ≤ M) (ms : M ≤ t^21662)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^21662 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^21662*(M*M) → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^21662 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(2*v) < localOrder A M k ∧
      ∑ j ∈ range (t^(2*v)), W (k*(j+1))^2 ≤ (t:ℝ)^195 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp := (pow_pos p _).trans_le room
  have tp₀ := zero_lt_one.trans_le tp'
  let Z (k : ℕ) := clipSquare t I (W k)
  have clip (i) : 0 ≤ Z i ∧ Z i ≤ W i := clip_le tp₀ (unit i).1
  have entry := clip_start tp' ib start
  have init : (t:ℝ)^3 ≤ quality A Z M 1 := by
    rw [quality,initial_order clear]
    exact score_lower big room entry
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  have cap (i : ℕ) : quality A Z M i ≤ (t:ℝ)^21662 :=
    (quality_le _ _ _ _ (clip i).1 ((clip i).2.trans (unit i).2)).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,h,gain⟩ := local_maximum (by omega : 2 ≤ t) mp
    (one_lt_two.trans (two.trans_le init)) cap
  have a := init.trans h
  have r : 2 < localOrder A M k := by
    have z := (two.trans_le a).trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ (clip k).1 ((clip k).2.trans (unit k).2) (n := 2)))
    exact_mod_cast z
  have small (j : ℕ) (jp : 0 < j) (l : 2*j < localOrder A M k) :
      W (k*j) ≤ ((t:ℝ)^I)⁻¹ := by
    have jm := local_bound A M k
    refine low _ (Nat.mul_pos kp jp)
      (Nat.mul_le_mul km ((by omega : j ≤ M).trans (Nat.le_mul_of_pos_right _ mp)))
      (local_clear (M := M) jp (by omega)) ?_
    rw [mul_assoc]
    exact local_clear (M := M) (by omega) (by omega)
  have one : W k ≤ ((t:ℝ)^I)⁻¹ := by simpa using small 1 (by decide) (by omega)
  have large : ((t:ℝ)^B)⁻¹ ≤ W k := by
    apply clip_floor tp₀ ib (unit k).1
    rw [quality,initial_order clear] at h
    exact score_floor mp (local_bound A M k) (clip k).1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) entry 2)
        (by positivity)).trans h)
  obtain ⟨v,iv,vb,vlo,vhi⟩ := choose_exponent tp' ib large one
  have vp : 0 < v := by omega
  have b := score_room big vp (clip k).1 ((clip k).2.trans vhi) a
  refine ⟨k,kp,km,v,iv,vb,vlo,b,?_⟩
  have rm := local_bound A M k
  have u := root_average big mp (ms.trans (Nat.pow_le_pow_right p (by decide : 21662 ≤ 21762)))
    (by omega : t^(2*v) ≤ M) (step k kp km) (clip k).1 gain
  apply le_of_mul_le_mul_left _ (pow_pos tp₀ I)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (t^(2*v)), Z (k*(j+1)) := by
      refine sum_congr rfl fun j hj => ?_
      have l := mem_range.mp hj
      simp only [Z,clipSquare]
      rw [min_eq_left (small (j+1) (by omega) (by omega))]
    _ ≤ _ := u.trans (by
      simp only [Z,clipSquare]
      rw [min_eq_left one,mul_left_comm ((t:ℝ)^193),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (root_tail big vp (unit k).1 vhi) (by positivity))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Select a power whose mean square costs at most a small fixed power of the base relative to its first trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M B I : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

set_option exponentiation.threshold 25000000

theorem balanced_trace (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : t^(2*B+3) ≤ M) (ms : M ≤ t^21662)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^21662 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^21662 → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^21662 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(2*v) < localOrder A M k ∧
      ∑ j ∈ range (t^(2*v)), W (k*(j+1))^2 ≤ (t:ℝ)^315 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp := (pow_pos p _).trans_le room
  have init : (t:ℝ)^3 ≤ quality A W M 1 := by
    rw [quality,initial_order clear]
    exact score_lower big room start
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  have cap (i : ℕ) : quality A W M i ≤ (t:ℝ)^21662 :=
    (quality_le _ _ _ _ (unit i).1 (unit i).2).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,h,gain⟩ := local_maximum (by omega : 2 ≤ t) mp
    (one_lt_two.trans (two.trans_le init)) cap
  have a := init.trans h
  have r : 2 < localOrder A M k := by
    have z := (two.trans_le a).trans_le
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (unit k).1 (unit k).2 (n := 2)))
    exact_mod_cast z
  have one := local_clear (by decide : 0 < 1) (show 1 < localOrder A M k by omega)
  have small := low k kp km (by simpa using one) (local_clear (by decide) r)
  have large : ((t:ℝ)^B)⁻¹ ≤ W k := by
    rw [quality,initial_order clear] at h
    exact score_floor mp (local_bound A M k) (unit k).1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) start 2)
        (by positivity)).trans h)
  obtain ⟨v,iv,vb,vlo,vhi⟩ := choose_exponent tp' ib large small
  have vp : 0 < v := by omega
  have b := score_room big vp (unit k).1 vhi a
  refine ⟨k,kp,km,v,iv,vb,vlo,b,?_⟩
  have rm := local_bound A M k
  exact (stable_powers big scale mp ms (by omega : t^(2*v) ≤ M)
    (step k kp km) gain).trans (weighted_cost big vp (unit k).1 vhi)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Bookkeeping of coefficients under matrix multiplication and normalized trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Uniform first-order estimates at a finite step in a normed algebra. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Expectation of the derivative via a finite difference and the moment comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
    |expect law (changeBy V f) - expect law f| ≤ C*(tower t 30410)⁻¹ := by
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
    s * |law.mean g| ≤ C*(tower t 30410)⁻¹ + s^2*D :=
  (b.average law h).trans (add_le_add (u.poly v ord p) le_rfl)

def stride (t : ℕ) := (tower t 30390)⁻¹

theorem stride_pos (t : ℕ) : 0 < stride t := inv_pos.mpr (tower_pos _ _)

theorem stride_le (t : ℕ) : stride t ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)

theorem stride_budget (big : 6000001 ≤ t) (c : C ≤ tower t 30360) (d : D ≤ tower t 30360) :
    C*(tower t 30410)⁻¹ + stride t ^2*D ≤ stride t * (tower t 30370)⁻¹ := by
  have h : (tower t 30410)⁻¹ ≤ stride t ^2 := by
    rw [stride,inv_pow]
    apply inv_anti₀ (pow_pos (tower_pos t 30390) 2)
    exact tower_raise big (by decide) (by omega)
  have e : 2 * tower t 30360 * tower t 30370 ≤ tower t 30390 := by
    have l : 2 ≤ tower t 30370 :=
      (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine le_trans ?_ (tower_raise (k := 30370) (j := 30390) (m := 3) big (by decide) (by omega))
    rw [pow_succ,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul l (tower_mono big (a := 30360) (b := 30370) (by decide))
      (tower_pos _ _).le (tower_pos _ _).le) (tower_pos _ _).le
  have a : 2 * tower t 30360 * stride t ≤ (tower t 30370)⁻¹ := by
    rw [stride,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact e
  refine (add_le_add (mul_le_mul c h (inv_nonneg.mpr (tower_pos _ _).le) (tower_pos _ _).le)
    (mul_le_mul_of_nonneg_left d (sq_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (stride_pos _).le)
  exact le_of_eq (by ring)

theorem integral_derivative (big : 6000001 ≤ t) (u : MomentLaw law t Q J K)
    (v : Admissible Q J K V) (ord : m ≤ momentOrder t (finrank ℝ E)) (p : PolyTest m C f)
    (b : Jet V (stride t) D f g) (c : C ≤ tower t 30360) (d : D ≤ tower t 30360) :
    |law.mean g| ≤ (tower t 30370)⁻¹ :=
  le_of_mul_le_mul_left ((mean_shift u v ord p b (stride_pos _).le).trans
    (stride_budget big c d)) (stride_pos _)

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Joint bounds on the degree, coefficient cost and first-order error of a matrix word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
    (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^900001) :
    MatrixWord V t (m+n+1) (fun U => f U*g U) (fun U => F U*g U+f U*G U) :=
  ⟨(p.test.mul q.test).weaken (Nat.le_succ _) (wordBudget_prod _ _
     (adjusted_dim big dim _ (by decide))),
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
    |law.mean v| ≤ (tower t 30370)⁻¹ := by
  have e : wordBudget t m ≤ tower t 30360 := tensor_power big (l.trans (moment_order_le big _)) (by decide)
  exact integral_derivative big h s l p.test p.jet e e
end
end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! The derivative of U Z U* along a left rotation is the commutator with its generator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

def spun (Z : E →L[ℝ] E) (U : Rot E) := op U * Z * adjoint (op U)

omit [FiniteDimensional ℝ E] in
theorem mul_small (a : ‖X‖ ≤ 1) (b : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)

theorem spun_small (a : ‖Z‖ ≤ 1) (U : Rot E) : ‖spun Z U‖ ≤ 1 :=
  mul_small (mul_small (norm_op _) a) ((adjoint.norm_map _).le.trans (norm_op _))

theorem MatrixWord.adj (p : MatrixWord V t m f F) :
    MatrixWord V t m (fun U => adjoint (f U)) (fun U => adjoint (F U)) := by
  refine ⟨p.test.adj,fun U => (adjoint.norm_map _).le.trans (p.jet.val U),
    fun U => (adjoint.norm_map _).le.trans (p.jet.der U),?_⟩
  intro U
  have j := p.jet.rem U
  rw [← adjoint.norm_map (f (V*U)-f U-stride t • F U),map_sub,map_sub,map_smulₛₗ] at j
  simpa using j

theorem Tangent.matrix (h : Tangent Q J K H) (t : ℕ) :
    MatrixWord (h.cayley (stride t)) t 1 op (fun U => H*op U) := by
  refine ⟨test_op.weaken le_rfl (wordBudget_one _ _),
    fun U => (norm_op U).trans (wordBudget_one _ _),
    fun U => (mul_small h.bound (norm_op U)).trans (wordBudget_one _ _),?_⟩
  intro U
  rw [map_mul]
  have e : op (h.cayley (stride t))*op U - op U - stride t • (H*op U) =
      (op (h.cayley (stride t))-1-stride t • H)*op U := by
    rw [sub_mul,sub_mul,one_mul,smul_mul_assoc]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul (h.remainder _) ((norm_op _).trans
    (wordBudget_one _ _)) (norm_nonneg _) (sq_nonneg _))

theorem spun_deriv (h : Tangent Q J K H) (U : Rot E) :
    (H*op U*Z+op U*0)*adjoint (op U) + op U*Z*adjoint (H*op U) =
      H*spun Z U - spun Z U*H := by
  rw [transpose_mul,h.skew,mul_neg,mul_neg,mul_zero,add_zero,spun,sub_eq_add_neg]
  simp only [mul_assoc]

theorem Tangent.spun (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (z : ‖Z‖ ≤ 1) :
    MatrixWord (h.cayley (stride t)) t 4 (Sketch.spun Z)
      (fun U => H*Sketch.spun Z U - Sketch.spun Z U*H) := by
  have c := (((h.matrix t).mul (MatrixWord.fixed z) big dim).mul (h.matrix t).adj big dim)
  simp_rw [spun_deriv h] at c
  exact c

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Inserting the commutator at each occurrence of the moving letter in an alternating product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {J K H X Y Z B : E →L[ℝ] E} {k m : ℕ}

def altWord (X Y : E →L[ℝ] E) (k : ℕ) := Y*(X*Y)^k

def insertTerm (X Y H : E →L[ℝ] E) (i j : ℕ) :=
  (Y*X)^i*H*altWord X Y j - altWord X Y i*H*(X*Y)^j

def insertions (X Y H : E →L[ℝ] E) (k : ℕ) : E →L[ℝ] E :=
  ∑ i ∈ range (k+1), insertTerm X Y H i (k-i)

theorem alt_zero (X Y : E →L[ℝ] E) : altWord X Y 0 = Y := by
  simp [altWord]

theorem alt_succ (X Y : E →L[ℝ] E) (k : ℕ) :
    altWord X Y (k+1) = Y*X*altWord X Y k := by
  rw [altWord,altWord,pow_succ']
  simp only [mul_assoc]

theorem alt_reverse (X Y : E →L[ℝ] E) (k : ℕ) :
    altWord X Y k = (Y*X)^k * Y := by
  induction k with
  | zero => simp [alt_zero]
  | succ k ih => rw [alt_succ,ih,pow_succ']; simp only [mul_assoc]

theorem alt_power (X Y : E →L[ℝ] E) (k : ℕ) :
    X * altWord X Y k = (X*Y)^(k+1) := by
  rw [altWord,← mul_assoc,← pow_succ']

theorem insert_zero (X Y H : E →L[ℝ] E) : insertions X Y H 0 = H*Y - Y*H := by
  simp [insertions,insertTerm,alt_zero]

theorem insertTerm_step (X Y H : E →L[ℝ] E) (i j : ℕ) :
    insertTerm X Y H (i+1) j = Y*X*insertTerm X Y H i j := by
  rw [insertTerm,insertTerm,pow_succ',alt_succ]
  simp only [mul_sub,mul_assoc]

theorem insert_succ (X Y H : E →L[ℝ] E) (k : ℕ) :
    insertions X Y H (k+1) =
      (H*Y-Y*H)*(X*altWord X Y k)+Y*(X*insertions X Y H k) := by
  rw [insertions,sum_range_succ',add_comm,insertions,← mul_assoc Y X,Finset.mul_sum]
  congr 1
  · rw [Nat.sub_zero,insertTerm,pow_zero,one_mul,alt_zero,alt_succ,alt_power,sub_mul,
      ← alt_power]
    simp only [mul_assoc]
  apply sum_congr rfl
  intro i _
  rw [Nat.succ_sub_succ_eq_sub,insertTerm_step]

theorem alt_small (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (k : ℕ) :
    ‖altWord X Y k‖ ≤ 1 := by
  induction k with
  | zero => rwa [alt_zero]
  | succ k ih => rw [alt_succ]; exact mul_small (mul_small y x) ih

theorem pow_small (x : ‖X‖ ≤ 1) (k : ℕ) : ‖X^k‖ ≤ 1 := by
  induction k with
  | zero => simpa only [pow_zero,map_one] using norm_op (1 : Rot E)
  | succ k ih => rw [pow_succ]; exact mul_small ih x

def SmallTracePairing (H : E →L[ℝ] E) (ε : ℝ) :=
  ∀ D : E →L[ℝ] E, ‖D‖ ≤ 1 → |tau (D*H)| ≤ ε

variable {ε : ℝ}

theorem SmallTracePairing.sandwich (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    |tau (X*H*Y)| ≤ ε := by
  rw [tau_comm,← mul_assoc]
  exact h _ (mul_small y x)

theorem SmallTracePairing.term (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (b : ‖B‖ ≤ 1) (i j : ℕ) :
    |tau (B*insertTerm X Y H i j)| ≤ 2*ε := by
  rw [insertTerm,mul_sub,map_sub,two_mul]
  simp only [← mul_assoc]
  exact (abs_sub _ _).trans (add_le_add
    (h.sandwich (mul_small b (pow_small (mul_small y x) _)) (alt_small x y j))
    (h.sandwich (mul_small b (alt_small x y i)) (pow_small (mul_small x y) _)))

theorem SmallTracePairing.insert (h : SmallTracePairing H ε) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (b : ‖B‖ ≤ 1) (k : ℕ) :
    |tau (B*insertions X Y H k)| ≤ (k+1:ℝ)*(2*ε) := by
  rw [insertions,mul_sum,map_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h.term x y b i (k-i)).trans_eq
    (by simp))

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end

/-! Integration by parts for alternating words with a controlled weight in the moment law. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Thin.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

theorem Tangent.alt (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (k : ℕ) :
    MatrixWord (h.cayley (stride t)) t (5*k+4) (fun U => altWord X (Sketch.spun Z U) k)
      (fun U => insertions X (Sketch.spun Z U) H k) := by
  induction k with
  | zero =>
    simp only [mul_zero,zero_add,alt_zero,insert_zero]
    exact h.spun big dim z
  | succ k ih =>
    have a := (h.spun big dim z).mul (.fixed_mul x ih) big dim
    rw [show 5*(k+1)+4 = 4+(5*k+4)+1 by omega]
    simp only [alt_succ,insert_succ,mul_assoc] at a ⊢
    exact a

def Weight (V : Rot E) (t m : ℕ) (D : ℝ) (f : Rot E → ℝ) :=
  ∃ v, RealWord V t m f v ∧ ∀ U, |v U| ≤ D

omit [FiniteDimensional ℝ E] in
theorem Weight.weaken (p : Weight V t m C u) (l : m ≤ n) (c : C ≤ D) : Weight V t n D u := by
  obtain ⟨v,h,b⟩ := p
  exact ⟨v,h.weaken l,fun U => (b _).trans c⟩

omit [FiniteDimensional ℝ E] in
theorem weight_const {a : ℝ} (ha : |a| ≤ 1) :
    Weight (V : Rot E) t 0 0 (fun _ => a) := by
  have h := ha.trans (wordBudget_one t 0)
  exact ⟨fun _ => 0,⟨PolyTest.const _ h,Jet.const (by rwa [Real.norm_eq_abs])⟩,
    fun _ => by simp⟩

variable [Nontrivial E]

theorem Tangent.trace (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (k : ℕ) :
    RealWord (h.cayley (stride t)) t (5*k+4)
      (fun U => tau (B*altWord X (Sketch.spun Z U) k))
      (fun U => tau (B*insertions X (Sketch.spun Z U) H k)) :=
  (MatrixWord.fixed_mul b (h.alt big dim x z k)).tr

theorem Tangent.weight (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : SmallTracePairing H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*altWord X (Sketch.spun Z U) k)) :=
  ⟨_,h.trace big dim x z b k,fun U => l.insert x (spun_small z U) b k⟩

theorem Tangent.weighted (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^900001) (a : MomentLaw law t Q J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : SmallTracePairing B ε) (k : ℕ)
    (w : Weight (h.cayley (stride t)) t m D u) (ord : m + (5*k+4) + 1 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => u U * tau (B*insertions X (Sketch.spun Z U) H k))| ≤
      (tower t 30370)⁻¹ + D*ε := by
  obtain ⟨v,p,c⟩ := w
  have r := (p.mul (h.trace big dim x z b k) big).mean big a
    (h.admissible _) ord
  rw [Law.mean_add] at r
  have y : |law.mean (fun U => v U * tau (B*altWord X (Sketch.spun Z U) k))| ≤ D*ε := by
    rw [← expect_eq]
    apply expect_bound
    intro U
    rw [abs_mul]
    rw [tau_comm]
    exact mul_le_mul (c U) (l _ (alt_small x (spun_small z U) k))
      (abs_nonneg _) ((abs_nonneg _).trans (c U))
  have aux {a b r s : ℝ} (e : |a+b| ≤ r) (f : |a| ≤ s) : |b| ≤ r+s := by
    simpa only [add_sub_cancel_left] using (abs_sub (a+b) a).trans (add_le_add e f)
  exact aux r y

end Sketch
end BGT.Gap.Power.Rotations.Thin.Pilot
end
