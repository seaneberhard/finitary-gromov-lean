/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExternalEnd
public import PowerGap.PowerPhase

/-! Powers in the scalar algebra. -/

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


omit [FiniteDimensional ℝ E] in
theorem LineScalar.plus (u : LineScalar J K M) (v : LineScalar J K N) :
    LineScalar J K (M+N) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨e,f,g,h,rfl⟩ := v
  exact ⟨a+e,b+f,c+g,d+h,by simp only [add_smul]; abel⟩

omit [FiniteDimensional ℝ E] in
theorem LineScalar.scale (u : LineScalar J K M) (x : ℝ) : LineScalar J K (x • M) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  exact ⟨x*a,x*b,x*c,x*d,by simp only [smul_add,mul_smul]⟩

theorem LineScalar.spin (u : LineScalar J K M) (s : ScalarList J K) :
    LineScalar J K (J*M) ∧ LineScalar J K (K*M) := by
  have f {A : E →L[ℝ] E} (h : A=0 ∨ Imaginary A) : ∃ b : ℝ, A*A=b • (1:E →L[ℝ] E) := by
    rcases h with rfl|g
    · exact ⟨0,by simp⟩
    exact ⟨-1,by rw [g.square,neg_one_smul]⟩
  obtain ⟨j,w⟩ := f (scalar_cases s).1
  obtain ⟨k,v⟩ := f (scalar_cases s).2.1
  have g := (field_skew s).2.2.2
  obtain ⟨a,b,c,d,rfl⟩ := u
  constructor
  · refine ⟨b*j,a,d*j,c,?_⟩
    simp only [mul_add,mul_smul_comm,mul_one,← mul_assoc J J K,w,smul_mul_assoc,one_mul,
      smul_smul]
    abel
  · refine ⟨c*k,-(d*k),a,-b,?_⟩
    have e : K*(J*K)=-(k • J) := by rw [← mul_assoc,g,neg_mul,mul_assoc,v,mul_smul_comm,mul_one]
    simp only [mul_add,mul_smul_comm,mul_one,e,g,v,smul_neg,neg_smul,smul_smul]
    abel

theorem LineScalar.times (u : LineScalar J K M) (v : LineScalar J K N)
    (s : ScalarList J K) : LineScalar J K (M*N) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨l,r⟩ := v.spin s
  simp only [add_mul,smul_mul_assoc,one_mul,mul_assoc J K N]
  exact (((v.scale a).plus (l.scale b)).plus (r.scale c)).plus (((r.spin s).1).scale d)

theorem LineScalar.power (u : LineScalar J K M) (s : ScalarList J K) (j : ℕ) :
    LineScalar J K (M^j) := by
  induction j with
  | zero => exact ⟨1,0,0,0,by simp⟩
  | succ j ih => rw [pow_succ]; exact ih.times u s

end Front
end BGT.Gap.Power.Rotations
