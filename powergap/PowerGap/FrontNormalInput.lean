/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalAction

/-! The residual condition for every sufficiently short normal word. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


theorem NormalWord.residual (u : NormalWord A₁ T n X)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (d : 0 ≤ a) (r : ‖P₀‖ ≤ 1) (w : Residual A₁ Q P₀ a) :
    ‖offset X * adjoint P₀‖ ≤ (n:ℝ)*(b+2*a) := by
  by_contra! l
  obtain ⟨v,m,g⟩ := unit_witness (by positivity) l
  have e (V : Rot E) (h : V ∈ A₁) :
      ‖Qᗮ.starProjection (V.symm (adjoint P₀ v))‖ ≤ a := by
    have s := ((adjoint.norm_map _).le.trans (w V h))
    rw [transpose_mul,adjoint_tilt] at s
    have i := ((tilted Qᗮ V*adjoint P₀).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) m).trans s)
    change ‖tilted Qᗮ V (adjoint P₀ v)‖ ≤ a at i
    rwa [tilted_apply,V.norm_map] at i
  refine g.not_ge ((u.action q p e).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right p ?_) le_rfl) (by positivity)))
  exact mesh_contract ((adjoint.norm_map _).le.trans r) m

def halfOffset (X : Rot E) := (1/2:ℝ) • offset X

omit [FiniteDimensional ℝ E] in
theorem offset_two (X : Rot E) : ‖offset X‖ ≤ 2 := by
  have a : ‖(1:E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun z => by simp
  exact (norm_sub_le (op X) 1).trans ((add_le_add (norm_op X) a).trans_eq (by norm_num))

theorem NormalWord.thin (u : NormalWord A₁ T n X)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (r : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (cost : (n:ℝ)*(b+2*(tower t 22708000)⁻¹) ≤ 1/100000) :
    ThinInput t A₁ Q (halfOffset X) := by
  unfold ThinInput halfOffset
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [offset_two X]
  · rw [vec_smul,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [r,sq_nonneg ‖vec (offset X)‖]
  intro P v w
  rw [← adjoint.norm_map,transpose_mul,adjoint_adjoint,smul_mul_assoc,norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  linarith only [(u.residual q p (inv_nonneg.mpr (tower_pos _ _).le) v w).trans cost]

end Front
end BGT.Gap.Power.Rotations
