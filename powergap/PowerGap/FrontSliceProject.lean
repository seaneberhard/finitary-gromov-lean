/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSliceAxis

/-! A large projection on which the averaged exceptional projection has norm at most one half. -/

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
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}


structure Screen (Q P : Submodule ℝ E) (μ : Law E) : Prop where
  rk : finrank ℝ Pᗮ ≤ 4*finrank ℝ Q
  reduce : ∀ N, μ.mean (tilted Q)*N = N*μ.mean (tilted Q) →
    P.starProjection*N = N*P.starProjection
  small : ‖μ.mean (tilted Q)*P.starProjection‖ ≤ 1/2

theorem screen_exists (μ : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Fixed D id (μ.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a) :
    ∃ P, Screen Q P μ ∧ Fixed D id P.starProjection a := by
  obtain ⟨f,v,h⟩ := exists_diagonal (tilted_symmetric μ Q)
  have tr := trace_tilt_mean Q μ
  rw [realTr_basis f] at tr
  simp only [diag_entry h] at tr
  have nn (i) : 0 ≤ v i := by
    rw [← diag_entry h,real_inner_comm]
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun j hj => mul_nonneg (μ.pos j hj) (sq_nonneg _)
  obtain ⟨u,s,c,l⟩ := slice_gap gp (by rw [Fintype.card_fin];exact fit) nn tr
  refine ⟨(axis f u)ᗮ,⟨?_,fun N e => upper_comm h c gp e,lower_cut h c gp l⟩,
    fixed_orthogonal ?_⟩
  · rw [orthogonal_orthogonal,axis_rank]
    exact s
  intro X x
  have w := h.cut (X:=op X) c gp (fix _ x)
  rw [Fintype.card_fin] at w
  exact w.trans room

end Front
end BGT.Gap.Power.Rotations
