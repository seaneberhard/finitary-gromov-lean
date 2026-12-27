/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLineScalar

/-! Homogeneous off-line bounds for the polarization test. -/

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


omit [FiniteDimensional ℝ E] in
theorem scaled_line (J K : E →L[ℝ] E) (x : E) (c : ℝ) :
    fieldLine J K (c • x) ≤ fieldLine J K x := by
  obtain ⟨a,b,d,e⟩ := (fieldLine_le (J:=J) (K:=K) (x:=x)).mp le_rfl
  rw [fieldLine_le,map_smul,map_smul,map_smul]
  exact ⟨smul_mem _ _ a,smul_mem _ _ b,smul_mem _ _ d,smul_mem _ _ e⟩

theorem off_bound (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (h : fieldLine J K x ≤ Qᗮ) (w : y ∈ (fieldLine J K x)ᗮ)
    (u : ‖x‖ ≤ 2) (v : ‖y‖ ≤ 2) :
    |⟪A₀ x,y⟫| ≤ 4*a := by
  by_cases z : x = 0
  · rw [z,map_zero,inner_zero_left,abs_zero]
    positivity
  have d := norm_pos_iff.mpr z
  have m := scaled_line J K x ‖x‖⁻¹
  have l : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),inv_mul_cancel₀ d.ne']
  have r := (abs_real_inner_le_norm (offLine J K A₀ (‖x‖⁻¹ • x)) y).trans
    (mul_le_mul (c _ (m.trans h) l) v (norm_nonneg _) p)
  rw [offLine,inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (orthogonal_le m w),map_smul,real_inner_smul_left,
    abs_mul,abs_of_pos (inv_pos.mpr d),inv_mul_le_iff₀ d] at r
  exact r.trans ((mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ a*2)).trans_eq (by ring))

end Front
end BGT.Gap.Power.Rotations
