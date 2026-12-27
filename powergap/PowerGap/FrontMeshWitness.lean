/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMeshCut

/-! Reduce large operator norm to a single positive directional test. -/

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

variable {C₁ C₂ : Finset E}


omit [FiniteDimensional ℝ E] in
theorem mesh_contract (p : ‖M‖ ≤ 1) (v : ‖x‖ ≤ 1) : ‖M x‖ ≤ 1 :=
  (M.le_opNorm x).trans ((mul_le_mul p v (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

omit [FiniteDimensional ℝ E] in
theorem unit_witness (p : 0 ≤ a) (h : a < ‖M‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ a < ‖M x‖ := by
  by_contra! u
  apply h.not_ge
  apply opNorm_le_bound _ p
  intro y
  by_cases v : y = 0
  · simp [v]
  have b := norm_pos_iff.mpr v
  have m := u (‖y‖⁻¹ • y) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ b.ne'])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ b,mul_comm] at m
  exact m

theorem mesh_witness (p : ‖M‖ ≤ 1) (u : ImageMesh (adjoint M) C₁)
    (v : ImageMesh M C₂) (h : 1/1000 < ‖M*op X*M‖) :
    ∃ i ∈ C₁, ∃ j ∈ C₂, 1/2000 < ⟪adjoint M i,X (M j)⟫ := by
  obtain ⟨y,q,d⟩ := unit_witness (by norm_num) h
  by_contra! m
  refine d.not_ge (norm_from_tests _ ?_)
  intro x r
  obtain ⟨i,hi,a⟩ := u.near x r
  obtain ⟨j,hj,b⟩ := v.near y q
  have s := ((real_inner_le_norm (adjoint M x-adjoint M i) (X (M y))).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((X.norm_map _).le.trans (mesh_contract p q)))).trans a
  have t := ((real_inner_le_norm (adjoint M i) (X (M y-M j))).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (mesh_contract ((adjoint.norm_map _).le.trans p) (u.unit i hi)))).trans ((X.norm_map _).le.trans b)
  rw [inner_sub_left] at s
  rw [map_sub,inner_sub_right] at t
  change ⟪M (X (M y)),x⟫ ≤ _
  rw [real_inner_comm,← adjoint_inner_left]
  linarith only [s,t,m i hi j hj]

end Front
end BGT.Gap.Power.Rotations
