/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RealTrace

/-! Bookkeeping of coefficients under matrix multiplication and normalized trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
