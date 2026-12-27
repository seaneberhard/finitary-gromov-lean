/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnField

/-! Orthogonality to scalar matrices over the full field. -/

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


theorem LineScalar.blank (s : ScalarList J K) (u : LineScalar J K N)
    (c : J*M=M*J) (e : ctau J M=0) : ⟪frame N,frame M⟫=0 := by
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  rw [ctau_re,Complex.zero_re] at a
  rw [ctau_im,Complex.zero_im] at b
  obtain ⟨j,k,g,h⟩ := field_skew s
  have r : tau (adjoint K*M) = 0 ∧ tau (adjoint (J*K)*M) = 0 := by
    rcases s with ⟨rfl,rfl⟩|⟨_,rfl⟩|⟨l,_,_⟩
    · simp
    · simp
    have f : (J*K)*J = -(J*(J*K)) := by rw [mul_assoc,h,mul_neg]
    rw [k,g,neg_mul,neg_mul,map_neg,map_neg,tau_invisible l h c,tau_invisible l f c,neg_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨u,v,w,m,rfl⟩ := u
  rw [frame_inner]
  simp only [map_add,map_smul,adjoint_one,add_mul,smul_mul_assoc,one_mul,a,b,r.1,r.2,
    smul_zero,add_zero]

theorem deviation_zero [Nontrivial E] (s : ScalarList J K) :
    ctau J (deviation J X)=0 := by
  have e := ctau_scale_product s (op X) 1
  rw [ctau_one (field_skew s).1,mul_one,mul_one] at e
  rw [deviation,ctau_sub,e,sub_self]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.of_complex (J K : E →L[ℝ] E) (u : ℂ) :
    LineScalar J K (scaleMatrix J u) := ⟨u.re,u.im,0,0,by simp [scaleMatrix]⟩

end Front
end BGT.Gap.Power.Rotations
