/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlAdmit

/-! Selecting a scalar from a possibly nonunit vector, and bounding its error at one point. -/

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

theorem line_fit (s : ScalarList J K) (h : y ∈ fieldLine J K x)
    (n : ‖x‖ = 1) (m : ‖y‖ ≤ 1) :
    ∃ M, LineScalar J K M ∧ M x = y ∧ ‖M‖ ≤ 1 := by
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
  rw [← w] at m
  obtain ⟨q,p,e⟩ : Scaled M := s.scaled a b c d
  have id : ‖M x‖^2 = q := by
    rw [← real_inner_self_eq_norm_sq,← M.adjoint_inner_left]
    change ⟪(adjoint M * M) x,x⟫ = q
    rw [e,smul_apply,real_inner_smul_left]
    change q*⟪x,x⟫ = q
    rw [real_inner_self_eq_norm_sq,n,one_pow,mul_one]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← norm_gram,e,norm_smul,Real.norm_of_nonneg p,← id]
  refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans (pow_le_one₀ (norm_nonneg _) m)
  exact opNorm_le_bound _ zero_le_one fun z => by simp


theorem sign_distance (r : x ∈ P) (n : ‖x‖ = 1)
    (h : commError M (negateOn P) ≤ a) :
    ‖M x-P.starProjection (M x)‖ ≤ a := by
  have v : M x-P.starProjection (M x) = Pᗮ.starProjection (M x) := by
    rw [sub_eq_iff_eq_add',starProjection_add_starProjection_orthogonal]
  have t : ‖M (negateOn P x)-negateOn P (M x)‖ ≤ a :=
    ((M*op (negateOn P)-op (negateOn P)*M).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans h)
  rw [negateOn_flip r,map_neg,negateOn,reflection_apply,two_smul] at t
  rw [show -M x-(Pᗮ.starProjection (M x)+Pᗮ.starProjection (M x)-M x) = -((2:ℝ) • Pᗮ.starProjection (M x))
    by rw [two_smul];abel,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at t
  rw [v]
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans t

end Front
end BGT.Gap.Power.Rotations
