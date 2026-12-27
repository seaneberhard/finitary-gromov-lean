/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalLong

/-! Column control in every frame used by a normal word near the identity. -/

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


theorem FieldDesign.normal_columns (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22718000 η) T n X)
    (le : n ≤ heightN t 22708000) (sm : ‖offset X‖ ≤ 1/4)
    (V : Rot E) (v : V ∈ (relatives s B)^windowN t 22718000 η) :
    GoodColumns J K Q (op (V⁻¹*X*V)) (tower t 22720000)⁻¹ ∧
      GoodColumns J K Q (adjoint (op (V⁻¹*X*V))) (tower t 22720000)⁻¹ := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  let N := reachNear t η
  have wt := m.normal_ball z u le
  obtain ⟨_,a,b⟩ := normal_span z.big le η
  have w : V ∈ (relatives s B)^N := pow_subset_pow_right o (by unfold N;omega) v
  have d := wt.conj o (relatives_inv s B) w le_rfl
  have p := (inv_pos.mpr (tower_pos t 22724000)).le
  have c := mul_le_mul_of_nonneg_right b p
  exact m.near_both z (d.relax o le_rfl (by omega : N+2*N ≤ 6*N) le_rfl)
    (mul_nonneg (by positivity) p) c ((shifted_size _ _).le.trans sm) le_rfl

end Front
end BGT.Gap.Power.Rotations
