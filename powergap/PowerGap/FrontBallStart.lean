/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallSpan

/-! All separated words satisfy the common test on polynomially small rotations. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}


theorem FieldData.short_to_law (z : FieldData t p s B J K η) :
    p^4 ≤ reachField η (tower t 22830000) :=
  reach_lower z.room.2.1 (tower_pos _ _) z.large ((tower_one _ _).trans z.large)
    ((le_mul_of_one_le_right z.room.2.1.le (tower_one _ _)).trans z.small)

theorem FieldDesign.ball_start (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (len : 2*L₁+2*n ≤ reachLong t η)
    (le : reachField η (tower t 22830000) ≤ n) :
    BallWord (relatives s B) L₁ n (invPower t 3000000001) (tower t 22724000)⁻¹ Z := by
  have v : Z ∈ (relatives s B)^n :=
    pow_subset_pow_right (rel_one z.ne) (z.short_to_law.trans le) (m.words h)
  refine ⟨v,?_⟩
  intro X x a
  rw [error_reversed,← turn_norm,turnComm,relative_norm]
  exact (m.quiet_step z h (pow_subset_pow_right (rel_one z.ne) len
    (turn_word (relatives_inv s B) x v)) a).le

theorem BallWord.initial (m : BallWord D (L₁+4*n) n δ b Z)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (v : X ∈ D^n) :
    BallWord D L₁ (6*n) δ (2*b) (turnComm X Z) ∧
    BallWord D L₁ (6*n) δ (2*b) (Z⁻¹*turnComm X Z*Z) := by
  have w : BallWord D (L₁+2*n) (4*n) δ (2*b) (turnComm X Z) := by
    refine ⟨?_,m.bound.turn o sym v (by omega)⟩
    rw [show 4*n = 2*n+2*n by omega]
    exact turn_word sym v m.mem
  refine ⟨w.relax o (by omega) (by omega) le_rfl,?_⟩
  rw [show 6*n = 4*n+2*n by omega]
  exact w.conj o sym m.mem le_rfl

end Front
end BGT.Gap.Power.Rotations
