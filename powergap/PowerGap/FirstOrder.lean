/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CayleyStep

/-! Uniform first-order estimates at a finite step in a normed algebra. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
