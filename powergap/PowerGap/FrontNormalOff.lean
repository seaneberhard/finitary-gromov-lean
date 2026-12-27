/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalPrice

/-! Column estimates for normalized-small words in the shorter normal alphabet. -/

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

variable {μ : Law E} {R₀ S₀ : Rot E}


omit [DecidableEq (Rot E)] in
theorem hs_inv (X : Rot E) : ‖vec (offset X⁻¹)‖ = ‖vec (offset X)‖ := by
  rw [← vec_adjoint (offset X),offset,offset,map_sub,reverse_adj,adjoint_one]

theorem FieldDesign.normal_off (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22712000 η) T n X)
    (le : n ≤ heightN t 22706000)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    GoodColumns J K Q (op X) (tower t 22710000)⁻¹ := by
  obtain ⟨μ,w,l⟩ := m.travel z
  obtain ⟨a,b⟩ := normal_fourth_price z.big z.dim
  have d := (pulse_ranks z.big z.high.le m.rank).1
  have i := z.big
  have j : 4 ≤ t^10 := le_trans (by omega : 4 ≤ t) (Nat.le_self_pow (by decide) _)
  intro x f r
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.mpr (tower_pos _ _)).le (by decide : 4 ≠ 0)).mp
  exact (l.fourth z.units d j f r (fun _ _ v => m.normal_average z u le w l h v)
    a (inv_nonneg.mpr (tower_pos _ _).le)).trans b

theorem FieldDesign.normal_both (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22712000 η) T n X)
    (le : n ≤ heightN t 22706000)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    GoodColumns J K Q (op X) (tower t 22710000)⁻¹ ∧
      GoodColumns J K Q (adjoint (op X)) (tower t 22710000)⁻¹ := by
  rw [reverse_adj]
  exact ⟨m.normal_off z u le h,m.normal_off z u.inv le (by rwa [hs_inv])⟩

end Front
end BGT.Gap.Power.Rotations
