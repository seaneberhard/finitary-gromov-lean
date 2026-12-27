/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlTrace

/-! Real parts of field scalars in traces against symmetric operators. -/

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


theorem LineScalar.real [Nontrivial E] (l : LineScalar J K N) (s : ScalarList J K) :
    N+adjoint N=(2*tau N) • (1:E →L[ℝ] E) := by
  obtain ⟨a,b,c,d,rfl⟩ := l
  obtain ⟨j,k,h,_⟩ := field_skew s
  have f {M : E →L[ℝ] E} (v : adjoint M = -M) : tau M = 0 :=
    (tau_adj M).symm.trans (tau_skew v)
  simp only [map_add,map_smul,adjoint_one,j,k,h,tau_one,f j,f k,f h,smul_eq_mul,mul_one,
    mul_zero,add_zero,smul_neg,two_mul,add_smul]
  abel

theorem LineScalar.product_trace [Nontrivial E] (l : LineScalar J K N) (s : ScalarList J K)
    (c : P₀*N=N*P₀) (sym : adjoint M=M) (sp : adjoint P₀=P₀) :
    tau (P₀*M*N)=tau (P₀*M)*tau N := by
  have h := tau_adj (N*(P₀*M))
  rw [transpose_mul,transpose_mul,sp,sym,tau_comm N] at h
  have k := congrArg (fun W => tau (W*(P₀*M))) (l.real s)
  rw [add_mul,map_add,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,tau_comm N,
    tau_comm (adjoint N)] at k
  have a : adjoint N*P₀=P₀*adjoint N := by
    simpa only [transpose_mul,sp] using congrArg adjoint c
  rw [mul_assoc M,← a,← mul_assoc,tau_comm (M*adjoint N),← mul_assoc] at h
  linarith only [h,k]

end Front
end BGT.Gap.Power.Rotations
