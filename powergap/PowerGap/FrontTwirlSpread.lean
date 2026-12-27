/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlLine

/-! Field transitivity transports the one-point approximation to every good direction. -/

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

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]


theorem restrict_op (p : 0 ≤ a) (u : ∀ x ∈ Q, ‖x‖ = 1 → ‖M x‖ ≤ a) :
    ‖M*Q.starProjection‖ ≤ a := by
  have z : ‖M.comp Q.subtypeL‖ ≤ a :=
    opNorm_le_of_unit_norm p fun x hx => u _ x.prop hx
  apply opNorm_le_of_unit_norm p
  intro x hx
  exact ((M.comp Q.subtypeL).le_opNorm ⟨Q.starProjection x,starProjection_apply_mem _ _⟩).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((Q.norm_starProjection_apply_le x).trans hx.le)).trans z)

theorem scalar_approx (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (u : ‖M‖ ≤ 1) (p : 0 ≤ a)
    (v : ∀ X, Admissible Q J K X → commError M X ≤ a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*Qᗮ.starProjection‖ ≤ 2*a := by
  obtain ⟨x,h,n⟩ := perp_unit (P:=Q) (by omega)
  let F := fieldLine J K x
  have fx : x ∈ F := (scalar_one J K).line x
  have sm := sign_distance fx n (v _ (field_sign s (field_free (Q:=Q) s (by rwa [f]))))
  obtain ⟨N,l,k,d⟩ := line_fit s (starProjection_apply_mem F (M x)) n
    ((F.norm_starProjection_apply_le _).trans (mesh_contract u n.le))
  refine ⟨N,l,d,restrict_op (by positivity) ?_⟩
  intro y g e
  obtain ⟨U,t,rfl⟩ := good_transitive s f dim h g (n.trans e.symm)
  have b : ‖M (U x)-U (M x)‖ ≤ a :=
    ((M*op U-op U*M).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans (v _ t))
  have j : N (U x) = U (N x) := DFunLike.congr_fun (l.comm t.left t.right) x
  rw [sub_apply,j,k,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (M x)) _).trans (add_le_add b ?_)
  rw [← map_sub,U.norm_map]
  exact sm

end Front
end BGT.Gap.Power.Rotations
