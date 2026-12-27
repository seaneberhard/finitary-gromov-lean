/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalSpan

/-! The ordinary word bound and the fixed operator ball test at the longest normal length. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


theorem FieldDesign.normal_long (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22718000 η) T n X)
    (le : n ≤ heightN t 22708000) :
    X ∈ (relatives s B)^windowN t 22720000 η := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  apply pow_subset_pow_right o (normal_span z.big le η).1
  exact u.mem (relatives_inv s B)
    (m.words.trans (pow_subset_pow_right o (z.short_to_law.trans (window_base _ _ _))))

theorem FieldDesign.normal_test (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22718000 η) T n X) :
    OnBall (relatives s B) (windowN t 22720000 η) (1/8)
      ((n:ℝ)*(tower t 22718000)⁻¹) X := by
  have l := (normal_span z.big (le_refl (heightN t 22708000)) η).2.1
  apply u.test (rel_one z.ne) (relatives_inv s B) _ l
  intro Z v Y y k
  rw [error_reversed]
  exact m.quiet_ball z v y k

theorem FieldDesign.normal_ball (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22718000 η) T n X)
    (le : n ≤ heightN t 22708000) :
    let N := reachNear t η
    BallWord (relatives s B) (conjugateCost t (6*N) η+2*N) N
      (invPower t 3000000001) ((n:ℝ)*(tower t 22724000)⁻¹) X := by
  let N := reachNear t η
  have o : 1 ∈ relatives s B := rel_one z.ne
  have a := (normal_span z.big le η).2.1
  obtain ⟨b,c⟩ := near_span z.big η
  refine ⟨pow_subset_pow_right o (by omega : windowN t 22720000 η ≤ N)
    (m.normal_long z u le),?_⟩
  exact u.test o (relatives_inv s B) (fun _ e => (m.ball_start z e c b).bound) (by omega)

end Front
end BGT.Gap.Power.Rotations
