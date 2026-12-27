/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTraceEnd

/-! On the good directions a linear map with small off-line columns is uniformly close to one scalar. -/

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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem line_vector (s : ScalarList J K) (h : y ∈ fieldLine J K x)
    (n : ‖x‖ = 1)  :
    ∃ M, LineScalar J K M ∧ M x = y ∧ ‖M‖ ≤ ‖y‖ := by
  obtain ⟨l,u,r,v,rfl⟩ := mem_sup.mp h
  obtain ⟨i,h₁,j,h₂,rfl⟩ := mem_sup.mp u
  obtain ⟨k,h₃,g,h₄,rfl⟩ := mem_sup.mp v
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h₁
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp h₂
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp h₃
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp h₄
  let M := a • (1:E →L[ℝ] E)+b • J+c • K+d • (J*K)
  have w : M x = a • x + b • J x + (c • K x + d • J (K x)) := by
    rw [← add_assoc]
    rfl
  refine ⟨M,⟨a,b,c,d,rfl⟩,w,?_⟩
  rw [← w]
  obtain ⟨q,p,e⟩ : Scaled M := s.scaled a b c d
  have id : ‖M x‖^2 = q := by
    rw [← real_inner_self_eq_norm_sq,← M.adjoint_inner_left]
    change ⟪(adjoint M * M) x,x⟫ = q
    rw [e,smul_apply,real_inner_smul_left]
    change q*⟪x,x⟫ = q
    rw [real_inner_self_eq_norm_sq,n,one_pow,mul_one]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_gram,e,norm_smul,Real.norm_of_nonneg p,← id]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  exact opNorm_le_bound _ zero_le_one fun z => by simp



theorem outside_subtract (g : GoodColumns J K Q M a) (l : LineScalar J K N) :
    GoodColumns J K Q (M-N) a := by
  intro x h e
  have w : N x ∈ (fieldLine J K x)ᗮᗮ := by rw [orthogonal_orthogonal]; exact l.line x
  rw [offLine,sub_apply,map_sub,((fieldLine J K x)ᗮ.starProjection_apply_eq_zero_iff).mpr w,sub_zero]
  exact g x h e

theorem uniform_scalar (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (p : 0 ≤ a)
    (g : GoodColumns J K Q M a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ ‖M‖ ∧
      ‖vec (M-N)‖^2 ≤ dR E*(9*a)^2+dR Q*‖M-N‖^2 := by
  obtain ⟨x,h,e⟩ := perp_unit (P:=Q) (by omega)
  let P := fieldLine J K x
  obtain ⟨N,l,m,b⟩ := line_vector s (P.starProjection_apply_mem (M x)) e
  have r : ‖N‖ ≤ ‖M‖ := b.trans ((P.norm_starProjection_apply_le _).trans
    ((M.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) e.le)))
  refine ⟨N,l,r,hs_columns ?_⟩
  intro y hy u
  have w := line_control s f dim p (outside_subtract g l) hy u h e
  change ‖(M-N) y‖ ≤ ‖P.starProjection ((M-N) x)‖+9*a at w
  rwa [sub_apply M N x,map_sub,m,starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),
    sub_self,norm_zero,zero_add] at w

end Front
end BGT.Gap.Power.Rotations
