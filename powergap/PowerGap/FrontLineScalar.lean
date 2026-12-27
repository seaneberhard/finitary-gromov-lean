/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPulseBound

/-! Testing a field line by an isometric scalar and transporting the test to other lines. -/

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


def LineScalar (J K M : E →L[ℝ] E) : Prop :=
  ∃ a b c d : ℝ, M = a • (1:E →L[ℝ] E)+b • J+c • K+d • (J*K)

omit [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.line (h : LineScalar J K M) (x : E) : M x ∈ fieldLine J K x := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  obtain ⟨u,v,w,s⟩ := (fieldLine_le (x:=x) (J:=J) (K:=K)).mp le_rfl
  simp only [add_apply,smul_apply]
  exact add_mem (add_mem (add_mem (smul_mem _ _ u) (smul_mem _ _ v)) (smul_mem _ _ w))
    (smul_mem _ _ s)

omit [FiniteDimensional ℝ E] in
theorem LineScalar.comm (h : LineScalar J K M)
    (j : J*op X = op X*J) (k : K*op X = op X*K) : M*op X = op X*M := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  have e : J*K*op X = op X*(J*K) := by rw [mul_assoc,k,← mul_assoc,j,mul_assoc]
  rw [add_mul,add_mul,add_mul,mul_add,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,j,k,e]

theorem line_scalar (s : ScalarList J K) (h : y ∈ fieldLine J K x)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) :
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
  rw [m,one_pow] at id
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← norm_gram,e,norm_smul,Real.norm_of_nonneg p,← id,one_mul]
  exact opNorm_le_bound _ zero_le_one fun z => by simp

end Front
end BGT.Gap.Power.Rotations
