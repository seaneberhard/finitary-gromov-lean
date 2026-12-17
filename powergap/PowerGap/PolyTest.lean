/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CayleyStep

/-! A dual norm for polynomials in real matrix coefficients. Multiplication adds degrees and multiplies costs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
