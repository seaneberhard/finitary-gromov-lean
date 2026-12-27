/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTailTrace

/-! Degree and coefficient bounds for the spectral test on the first draw. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}


def cross (M : E →L[ℝ] E) (R S : Rot E) := M*op (R*S⁻¹)*M

def gauge (M : E →L[ℝ] E) (k : ℕ) (R S : Rot E) := tailTrace (cross M R S) k

omit [FiniteDimensional ℝ E] in
theorem cross_short (p : ‖M‖ ≤ 1) (R S : Rot E) : ‖cross M R S‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans
    ((pulse_norm_mul _ _).trans p))

theorem cross_test (p : ‖M‖ ≤ 1) (S : Rot E) :
    MatrixTest 1 (dR E^2) (fun R => cross M R S) := by
  have q := (norm_mul_le (op S⁻¹) M).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans p)
  have t := ((MatrixTest.fixed p).mul test_op).mul (MatrixTest.fixed q)
  simp only [cross,map_mul,← mul_assoc]
  simp only [← mul_assoc] at t
  exact t.weaken (by decide) (by ring_nf;exact le_rfl)

theorem gauge_test (p : ‖M‖ ≤ 1) (k : ℕ) (S : Rot E) :
    PolyTest (2*k) (dR E * (dR E)^(6*k)) (fun R => gauge M k R S) := by
  have h := cross_test p S
  have a := h.adj.mul h
  have b (l : ℕ) : MatrixTest (2*l) ((dR E)^(6*l))
      (fun R => (adjoint (cross M R S) * cross M R S)^l) := by
    induction l with
    | zero =>
      simp only [mul_zero,pow_zero]
      exact MatrixTest.fixed (opNorm_le_bound _ zero_le_one fun _ => by simp)
    | succ l ih =>
      simp only [pow_succ _ l]
      exact (ih.mul a).weaken (by omega) (by rw [Nat.mul_succ,pow_add];ring_nf;exact le_rfl)
  let e := stdOrthonormalBasis ℝ E
  have g := poly_sum (I:=Fin (finrank ℝ E)) univ fun i _ =>
    b k (e i) (e i) (e.orthonormal.1 i).le (e.orthonormal.1 i).le
  simp only [card_univ,Fintype.card_fin] at g
  simp_rw [gauge,tailTrace,realTr_basis e]
  exact g

end Front
end BGT.Gap.Power.Rotations
