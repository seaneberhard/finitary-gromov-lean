/- Growth project. Correction of exceptional Fourier coefficients. Apache-2.0. -/
module
public import PowerGap.UniformAscent
public import PowerGap.UniformDigit
public import PowerGap.BridgeMean
public import PowerGap.CorrectUnit
public import PowerGap.PowerPhase
public import PowerGap.RotationDistance
public import PowerGap.ScreenCard
public import PowerGap.UniformTests

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! On the good directions a linear map with small off-line columns is uniformly close to one scalar. -/

section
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

end

/-! Product bounds in the normalized Hilbert–Schmidt norm. -/

section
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

theorem frame_right_bound (M N : E →L[ℝ] E) : ‖frame (M*N)‖ ≤ ‖frame M‖*‖N‖ := by
  by_cases m : N = 0
  · rw [m,mul_zero,norm_zero,mul_zero]
    exact (frame_small _).trans_eq norm_zero
  have p := norm_pos_iff.mpr m
  have b : ‖‖N‖⁻¹ • N‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_cancel₀ p.ne']
  have h := vec_right_contraction M b
  rw [mul_smul_comm,vec_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
    inv_mul_le_iff₀ p,mul_comm ‖N‖] at h
  rw [frame,frame,norm_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem frame_complement [Nontrivial E] (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (m : ‖N‖ ≤ ‖M‖)
    (q : ‖vec (M-N)‖^2 ≤ dR E*(9*a)^2+dR Q*‖M-N‖^2) :
    ‖frame (M-N)‖ ≤ 9*a+‖M‖/50 := by
  have r := (norm_sub_le M N).trans (show ‖M‖+‖N‖ ≤ 2*‖M‖ by linarith only [m])
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r 2) (dR_nonneg Q)
  have u := mul_le_mul_of_nonneg_right small (sq_nonneg ‖M‖)
  have dp := dR_pos (E:=E)
  have w := mul_nonneg dp.le (mul_nonneg p (norm_nonneg M))
  rw [vec_scale] at q
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ dp
  linarith only [q,v,u,w]

theorem scalar_residual [Nontrivial E] (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q+8 < finrank ℝ E) (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (u : GoodColumns J K Q (op X) a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ ‖offset X‖ ∧
      ‖frame (offset X-N)‖ ≤ 9*a+‖offset X‖/50 := by
  obtain ⟨N,l,m,b⟩ := uniform_scalar s f dim p (outside_subtract u (scalar_one J K))
  exact ⟨N,l,m,frame_complement small p m b⟩

end

/-! Cancellation of an external conjugation against a commuting operator. -/

section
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

theorem external_orthogonal (X : Rot E) (w : M*op Z=op Z*M) :
    ⟪frame M,frame (op (Z⁻¹*X*Z)-op X)⟫=0 := by
  have h := congrArg (adjoint (E:=E) (F:=E)) w
  rw [transpose_mul,transpose_mul,reverse_adj] at h
  rw [frame_inner,map_mul op,map_mul op,mul_sub,map_sub,← mul_assoc,← mul_assoc,← h,
    mul_assoc (op Z⁻¹),tau_comm _ (op Z),← mul_assoc,← map_mul,mul_inv_cancel,
    map_one,one_mul,sub_self]

theorem external_le (X : Rot E) (w : M*op Z=op Z*M) :
    ‖frame (op (Z⁻¹*X*Z)-op X)‖ ≤ ‖frame (op (Z⁻¹*X*Z)-op X-M)‖ := by
  rw [frame_sub _ M]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_comm (frame M) _,external_orthogonal X w]
  linarith only [sq_nonneg ‖frame M‖]

omit [FiniteDimensional ℝ E] in
theorem relative_offset (X Y : Rot E) :
    op X*offset (X⁻¹*Y) = op Y-op X := by
  rw [offset,mul_sub,← map_mul, mul_inv_cancel_left,mul_one]

theorem external_gap (X : Rot E) (w : M*op Z=op Z*M) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ 2*‖frame (op X-M)‖ := by
  have c : op (Z⁻¹*X*Z)-M=op Z⁻¹*(op X-M)*op Z := by
    rw [mul_sub,sub_mul,map_mul op,map_mul op,mul_assoc (op Z⁻¹) M,w,← mul_assoc,
      ← map_mul op Z⁻¹ Z,inv_mul_cancel,map_one,one_mul]
  rw [← frame_left X,relative_offset,frame_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (frame M) _).trans ?_
  rw [norm_sub_rev (frame M),← frame_sub, c,frame_right,frame_left,frame_sub,two_mul]

end

/-! Trading proximity to a scalar for proximity of a relative word to the identity. -/

section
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

theorem relative_bound (x : ‖frame (op X-M)‖ ≤ a) (w : M*op Z=op Z*M)
    (v : N*op Z=op Z*N)
    (u : ‖N‖ ≤ ‖offset (X⁻¹*(Z⁻¹*X*Z))‖)
    (h : ‖frame (offset (X⁻¹*(Z⁻¹*X*Z))-N)‖ ≤ b) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ b+a*‖offset (X⁻¹*(Z⁻¹*X*Z))‖ := by
  have r : M*N*op Z=op Z*(M*N) := by rw [mul_assoc,v,← mul_assoc,w,mul_assoc]
  rw [← frame_left X,relative_offset]
  refine (external_le X r).trans ?_
  have e : op (Z⁻¹*X*Z)-op X-M*N =
      op X*(offset (X⁻¹*(Z⁻¹*X*Z))-N)+(op X-M)*N := by
    rw [mul_sub,relative_offset,sub_mul]
    abel_nf
  rw [e,frame,vec_add,smul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (frame_left X _).le.trans h
  exact (frame_right_bound _ _).trans (mul_le_mul x u (norm_nonneg _) ((norm_nonneg _).trans x))

theorem relative_small [Nontrivial E] (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q+8 < finrank ℝ E) (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (u : GoodColumns J K Q (op (X⁻¹*(Z⁻¹*X*Z))) a)
    (x : ‖frame (op X-M)‖ ≤ 1/100) (w : M*op Z=op Z*M)
    (j : J*op Z=op Z*J) (k : K*op Z=op Z*K) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ 9*a+‖offset (X⁻¹*(Z⁻¹*X*Z))‖/25 := by
  obtain ⟨N,l,r,b⟩ := scalar_residual s f dim small p u
  exact (relative_bound x w (l.comm j k) r b).trans
    (by linarith only [norm_nonneg (offset (X⁻¹*(Z⁻¹*X*Z)))])

end

/-! Absorbing the normalized scalar residual in the energy estimate. -/

section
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

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]

theorem external_absorb (big : 120000000 ≤ t) (p : 0 ≤ a)
    (u : b^2 ≤ 4*a^2+(tower t (220000*Θ.v-6800*Θ.u))⁻¹)
    (v : a ≤ 9*(tower t (220000*Θ.v-5900*Θ.u))⁻¹+b/25) : b ≤ (tower t (220000*Θ.v-8000*Θ.u))⁻¹ := by
  have l := inv_gap big (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) < (220000*Θ.v-6800*Θ.u))
    ((by norm_num : (4:ℝ) ≤ 80000).trans (tower_big (by omega : 6000001 ≤ t) _ (by (have := Θ.shape; omega))))
    (by omega : 2+1 ≤ t)
  have r := inv_const big (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) < (220000*Θ.v-5900*Θ.u))
    (by (have := Θ.shape; omega)) (by norm_num : (100:ℝ) ≤ 80000)
  by_contra! y
  have t₁ : a ≤ b/4 := by
    linarith only [y,r,v,inv_pos.mpr (tower_pos t (220000*Θ.v-8000*Θ.u))]
  have k := pow_le_pow_left₀ p t₁ 2
  have w := pow_lt_pow_left₀ y (inv_pos.mpr (tower_pos t (220000*Θ.v-8000*Θ.u))).le (by decide : 2 ≠ 0)
  linarith only [w,l,k,u,sq_nonneg b]

theorem external_price {d : ℕ} (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    2*(2*((d:ℝ)*(tower t (220000*Θ.v-1560*Θ.u))⁻¹+2*(tower t (220000*Θ.v-8000*Θ.u))⁻¹)+
      (tower t (220000*Θ.v-8000*Θ.u))⁻¹) ≤ (tower t (220000*Θ.v-23000*Θ.u))⁻¹ := by
  have q : (d:ℝ) ≤ tower t (220000*Θ.v-8000*Θ.u) := by
    simpa using dim_fee big wide dim (by (have := Θ.shape; omega) : 3 < (220000*Θ.v-8000*Θ.u))
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) < (220000*Θ.v-1560*Θ.u)) q
  linarith only [h,inv_const big (by (have := Θ.shape; omega) : (220000*Θ.v-23000*Θ.u) < (220000*Θ.v-8000*Θ.u))
    (by (have := Θ.shape; omega)) (by norm_num : (14:ℝ) ≤ 80000)]

end

/-! The relative word stays inside the normal window. -/

section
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

omit [FiniteDimensional ℝ E] in
theorem range_turn (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q l) (y : Z ∈ D^(k*q))
    (big : 120000000 ≤ t) (hl : l ≤ heightN t (220000*Θ.v-8800*Θ.u))
    (hk : k ≤ heightN t (220000*Θ.v-8800*Θ.u)) :
    turnComm X Z ∈ normalRange D T q (heightN t (220000*Θ.v-8000*Θ.u)) := by
  have r := range_act one sym x (word_inv sym y)
  rw [inv_inv] at r
  refine range_le one ?_ (range_mul one (range_inv sym x) r)
  have w := height_factor big (le_refl (heightN t (220000*Θ.v-8800*Θ.u))) (by (have := Θ.shape; omega))
    (by (have := Θ.shape; omega) : (220000*Θ.v-8800*Θ.u) < (220000*Θ.v-8000*Θ.u)) (by decide : 4 ≤ 80000)
  omega

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem external_rank (big : 120000000 ≤ t) (high : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (rank : finrank ℝ Q ≤ t^(indexDim-360*Θ.u)) : 10000*dR Q ≤ dR E := by
  have u : 10000*finrank ℝ Q ≤ finrank ℝ E := calc
    _ ≤ t*t^(indexDim-360*Θ.u) := Nat.mul_le_mul (by omega) rank
    _ = t^(indexDim-360*Θ.u+1) := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by omega : 0 < t) (by (have := Θ.shape; omega) : (indexDim-360*Θ.u+1) ≤ (indexDim-160*Θ.u))).trans high.le
  unfold dR
  exact_mod_cast u

end

/-! Near a scalar the external commutator is very small in operator norm. -/

section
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

theorem FieldDesign.external_comm [Nontrivial E]
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) l)
    (y : Z ∈ (relatives s B)^(k*reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (hl : l ≤ heightN t (220000*Θ.v-8800*Θ.u)) (hk : k ≤ heightN t (220000*Θ.v-8800*Θ.u))
    (c : M*op Z=op Z*M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    commError (op X) Z ≤ (tower t (220000*Θ.v-8000*Θ.u))⁻¹ := by
  have a : 1 ∈ relatives s B := rel_one z.ne
  have r := range_turn a (relatives_inv s B) x y z.big hl hk
  obtain ⟨i,u,v⟩ := range_normal a r z.big le_rfl
  have e : ‖vec (offset (turnComm X Z))‖^2 ≤ dR E/10^20 := by
    rw [vec_scale,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ dR_pos.le
    have f : ‖frame (offset (turnComm X Z))‖ ≤ 2*(1/10^12) :=
      (external_gap X c).trans (by gcongr)
    exact (pow_le_pow_left₀ (norm_nonneg _) f 2).trans (by norm_num)
  have p : i ≤ heightN t (220000*Θ.v-6800*Θ.u) := u.trans (height_le z.big (by (have := Θ.shape; omega)))
  have d := m.normal_spread z v p e
  unfold EnergyBound at d
  rw [vec_scale,← mul_assoc,mul_comm (4:ℝ) (dR E),mul_assoc,← mul_add] at d
  have g := (m.normal_both z (v.mono (pow_subset_pow_right a
    (window_mono z.big (by (have := Θ.shape; omega) : (220000*Θ.v-5900*Θ.u) ≤ (220000*Θ.v-5600*Θ.u)) η))) p e).1
  have rk := (pulse_ranks z.big z.high.le m.rank).1
  rw [← turn_norm]
  exact external_absorb z.big (norm_nonneg _)
    (le_of_mul_le_mul_left d dR_pos) (relative_small z.units m.field (by omega)
      (external_rank z.big z.high m.rank) (inv_pos.mpr (tower_pos _ _)).le g
      (h.trans (by norm_num)) c (word_central z.left y) (word_central z.right y))

end

/-! Every return persists on the same large projection. -/

section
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

theorem Shield.approx [Nontrivial E]
    (w : Shield (relatives s B) t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) l)
    (hl : l ≤ heightN t (220000*Θ.v-8800*Θ.u)) (r : 0 < n) (k : heightN t 80000*n ≤ heightN t (220000*Θ.v-8800*Θ.u))
    (c : LineScalar J K M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ P.starProjection*N=N*P.starProjection ∧
      ‖(op X-N)*P.starProjection‖ ≤ (tower t (220000*Θ.v-23000*Θ.u))⁻¹ := by
  have f : Fixed ((relatives s B)^(heightN t 80000*n*reachField η (tower t (220000*Θ.v-1360*Θ.u))))
      id (op X) (tower t (220000*Θ.v-8000*Θ.u))⁻¹ := by
    intro Z y
    exact m.external_comm z x y hl k (c.comm (word_central z.left y) (word_central z.right y)) h
  obtain ⟨N,L,u,v⟩ := w.scalar m z r (norm_op X) (inv_pos.mpr (tower_pos _ _)).le f
  exact ⟨N,L,u,w.central m z L,v.trans (external_price z.big z.wide z.dim)⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Powers in the scalar algebra. -/

section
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
  exact ⟨a+e,b+f,c+g,d+h,by simp only [add_smul]; abel_nf⟩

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
    abel_nf
  · refine ⟨c*k,-(d*k),a,-b,?_⟩
    have e : K*(J*K)=-(k • J) := by rw [← mul_assoc,g,neg_mul,mul_assoc,v,mul_smul_comm,mul_one]
    simp only [mul_add,mul_smul_comm,mul_one,e,g,v,smul_neg,neg_smul,smul_smul]
    abel_nf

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

end

/-! Orthogonality to scalar matrices over the full field. -/

section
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

end

/-! Converting scalar distance to a lower bound on bias. -/

section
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

theorem return_distance [Nontrivial E] (s : ScalarList J K) (u : LineScalar J K N)
    (c : J*op X=op X*J) :
    1-bias J X ≤ ‖frame (op X-N)‖^2 := by
  let R := scaleMatrix J (ctau J (op X))
  have n : LineScalar J K (N-R) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      u.plus ((LineScalar.of_complex J K (ctau J (op X))).scale (-1))
  have j : J*deviation J X=deviation J X*J := by
    have h : J*R=R*J := by
      simp only [R,scaleMatrix,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
    rw [deviation,mul_sub,sub_mul,c,h]
  have o := LineScalar.blank s n j (deviation_zero s)
  have d : op X-N=deviation J X-(N-R) := by unfold deviation R; abel_nf
  rw [d,frame_sub,norm_sub_sq_real,real_inner_comm (frame (N-R)),o,deviation_square s]
  have q : bias J X ≤ 1 := rotTrace_bound s X
  have p : 0 ≤ bias J X := norm_nonneg _
  nlinarith only [mul_nonneg p (sub_nonneg.mpr q),sq_nonneg ‖frame (N-R)‖]

end

/-! Following the powers on a fixed summand and paying the complementary rank once. -/

section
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
theorem contract_powers [Nontrivial E] (u : ‖N‖ ≤ 1) (i : ℕ) : ‖N^i‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) u)

theorem powers_near [Nontrivial E] (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖(op (X^i)-N^i)*P.starProjection‖ ≤ (i:ℝ)*ε := by
  induction i with
  | zero => simp
  | succ i ih =>
    have f : Commute P.starProjection N := j
    have h : (op (X^(i+1))-N^(i+1))*P.starProjection =
        op X*((op (X^i)-N^i)*P.starProjection)+(op X-N)*P.starProjection*N^i := by
      rw [pow_succ',pow_succ',map_mul op, mul_assoc (op X-N),(f.pow_right i).eq,
        ← mul_assoc,← mul_assoc,← add_mul,mul_sub,sub_mul (op X) N]
      abel_nf
    rw [h,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op X)).trans ih)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (contract_powers u i)).trans b)

theorem powers_frame [Nontrivial E] (g : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) (tp : 0 < t)
    (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖frame (op (X^i)-N^i)‖^2 ≤ 2*((i:ℝ)*ε) + ((t:ℝ)^70000)⁻¹*4 := by
  let A := op (X^i)-N^i
  have h : ‖A‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (contract_powers u _)).trans_eq (by norm_num))
  have r : ‖adjoint A‖ ≤ 2 := (adjoint.norm_map _).le.trans h
  have x : ‖adjoint A*A*P.starProjection‖ ≤ 2*((i:ℝ)*ε) := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul r (powers_near u j b i) (norm_nonneg _) (by norm_num))
  have v : ‖adjoint A*A‖ ≤ 4 := (norm_mul_le _ _).trans
    ((mul_le_mul r h (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  rw [frame_square]
  exact (le_abs_self _).trans ((trace_near g tp x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by positivity))))

end

/-! Range of the scalar approximation after taking powers. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem return_price (big : 120000000 ≤ t) (l : n ≤ heightN t (220000*Θ.v-26000*Θ.u)) :
    2*((n:ℝ)*(tower t (220000*Θ.v-23000*Θ.u))⁻¹)+((t:ℝ)^70000)⁻¹*4 ≤ (invPower t 4)^2 := by
  have h : 6000001 ≤ t := by omega
  have q : (n:ℝ) ≤ tower t (220000*Θ.v-26000*Θ.u) := by rw [← height_cast]; exact_mod_cast l
  have a := (inv_fee big (by (have := Θ.shape; omega) : (220000*Θ.v-26000*Θ.u) < (220000*Θ.v-23000*Θ.u)) q).trans
    (inv_step big (by (have := Θ.shape; omega) : 20000 ≤ (220000*Θ.v-26000*Θ.u)))
  have e := show 32*(tower t 20000)⁻¹ ≤ invPower t 70000 from by
    have q₀ : power t 70000 ≤ tower t 4 :=
      poly_under big le_rfl ((by omega : 70000 ≤ t).trans (Nat.le_self_pow (by decide) t)) (by decide)
    exact (inv_fee big (by decide : 4 < 20000) ((by norm_num : (32:ℝ) ≤ 80000).trans
      (tower_big h _ (by decide)))).trans (inv_anti₀ (power_pos h _) q₀)
  have f := invPower_gain h (by decide : 4+4 < 70000)
    (by norm_num : (6:ℝ) ≤ 6000001)
  have w : ((t:ℝ)^70000)⁻¹ = invPower t 70000 := by rw [invPower,power,Nat.cast_pow]
  rw [w,sq,invPower_mul]
  linarith only [e,a,f,invPower_pos h 70000]

end

/-! A high bias return is flat throughout the screen for orders. -/

section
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

theorem Platform.flat (v : Platform (relatives s B) T t n
      (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) l)
    (hl : l ≤ heightN t (220000*Θ.v-8800*Θ.u)) (b : 1-bias J X ≤ 1/10^28) :
    FlatPowers J X (heightN t (220000*Θ.v-26000*Θ.u)) (invPower t 4) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have h : ‖frame (deviation J X)‖ ≤ 1/10^12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [deviation_square z.units]
    nlinarith only [b,sq_nonneg (bias J X-1)]
  have k : heightN t 80000*n ≤ heightN t (220000*Θ.v-8800*Θ.u) := by
    exact (Nat.mul_le_mul_right n (height_le z.big (by (have := Θ.shape; omega) : 80000 ≤ (10000*Θ.u)))).trans
      (v.1.span.trans (height_le z.big (by (have := Θ.shape; omega))))
  obtain ⟨N,L,u,j,g⟩ := v.2.1.approx m z x hl v.1.pos k (LineScalar.of_complex _ _ _) h
  have c : Commute J (op X) := word_central z.left (in_range.mp x).1
  intro i hi
  have d : J*op (X^i)=op (X^i)*J := by rw [map_pow];exact (c.pow_right _).eq
  exact (return_distance z.units (L.power z.units i) d).trans
    ((powers_frame v.2.1.rk (by have := z.big;omega) u j g i).trans (return_price z.big hi))

end

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! A nearly scalar power on a large subspace is close there to a unit complex scalar. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

theorem even_scalar (s : ScalarList J K) (j : Imaginary J) (u : LineScalar J K N) :
    ∃ z : ℂ, evenPart J N = scaleMatrix J z := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  refine ⟨⟨a,b⟩,?_⟩
  have w : J*K*J = K := by
    rw [mul_assoc,(scalar_cases s).2.2,mul_neg,← mul_assoc,j.square,neg_one_mul,neg_neg]
  have e : J*(J*K)*J = J*K := by rw [mul_assoc,w]
  simp only [evenPart,scaleMatrix,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_one,e,w,j.square,neg_one_mul]
  module

theorem even_near (j : Imaginary J) (c : Commute J M) (v : Commute P.starProjection J)
    (a : ‖(M-N)*P.starProjection‖ ≤ ε) :
    ‖(M-evenPart J N)*P.starProjection‖ ≤ ε := by
  have h : J*M*J = -M := by rw [c.eq,mul_assoc,j.square,mul_neg_one]
  have e : (M-evenPart J N)*P.starProjection =
      (2:ℝ)⁻¹ • ((M-N)*P.starProjection + -(J*((M-N)*P.starProjection)*J)) := by
    rw [mul_assoc J _ J,mul_assoc (M-N),v.eq,← mul_assoc (M-N),← mul_assoc J,
        ← mul_assoc J,mul_sub J M,sub_mul (J*M) (J*N),h,evenPart]
    simp only [sub_mul,smul_mul_assoc,add_mul,neg_mul]
    module
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  have w : ‖J*((M-N)*P.starProjection)*J‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) j.norm).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) j.norm).trans a)))
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans ?_
  rw [norm_neg]
  linarith only [w,a]

theorem complex_scalar [Nontrivial E] (s : ScalarList J K) (u : LineScalar J K N)
    (b : ‖N‖ ≤ 1) (c : Commute J M) (v : Commute P.starProjection J)
    (a : ‖(M-N)*P.starProjection‖ ≤ ε) :
    ∃ z : ℂ, (J = 0 → z.im = 0) ∧ ‖z‖ ≤ 1 ∧ ‖(M-scaleMatrix J z)*P.starProjection‖ ≤ ε := by
  by_cases h : J = 0
  · subst J
    have k : K = 0 := by
      rcases s with s|s|s
      · exact s.2
      · exact s.2
      exact False.elim (by simpa using s.1.square)
    subst K
    obtain ⟨x,y,z,w,rfl⟩ := u
    refine ⟨(x:ℂ),fun _ => Complex.ofReal_im _,?_,?_⟩
    · simpa [norm_smul] using b
    simpa [scaleMatrix] using a
  have j := (scalar_cases s).1.resolve_left h
  obtain ⟨z,g⟩ := even_scalar s j u
  have e := j.even_bound b
  rw [g] at e
  refine ⟨z,fun h' => (h h').elim,?_,by rw [← g];exact even_near j c v a⟩
  apply le_of_sq_le_sq _ zero_le_one
  have f := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [← norm_gram,scale_gram j,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (sq_nonneg _)] at f
  exact f

theorem scalar_phase [Nontrivial E] (s : ScalarList J K)
    (pos : 0 < finrank ℝ P) (u : LineScalar J K N)
    (b : ‖N‖ ≤ 1) (c : Commute J (op (X^r))) (v : Commute P.starProjection J)
    (a : ‖(op (X^r)-N)*P.starProjection‖ ≤ ε) (d : 2*ε ≤ δ) :
    Spectrum.Plane.ScalarOn P J X r δ := by
  obtain ⟨z,rz,bz,g⟩ := complex_scalar s u b c v a
  let L := scaleMatrix J z
  have approx (x : P) : ‖op (X^r) x-L x‖ ≤ ε*‖x‖ := by
    have h := (( (op (X^r)-L)*P.starProjection ).le_opNorm (x:E)).trans
      (mul_le_mul_of_nonneg_right g (norm_nonneg _))
    rw [mul_apply_eq_comp,starProjection_mem_subspace_eq_self,sub_apply] at h
    exact h
  let e : Fin (finrank ℝ P) := ⟨0,pos⟩
  let f := stdOrthonormalBasis ℝ P
  have w := approx (f e)
  have l := (L.le_opNorm (f e:E)).trans
    (mul_le_mul_of_nonneg_right (scale_bound (scalar_cases s).1 z) (norm_nonneg _))
  have y := norm_sub_norm_le (op (X^r) (f e)) (L (f e))
  have m : ‖op (X^r) (f e)‖ = 1 := ((X^r).norm_map _).trans (f.orthonormal.norm_eq_one e)
  rw [m] at y
  rw [f.orthonormal.norm_eq_one,mul_one] at w
  rw [show ‖(f e:E)‖ = 1 from f.orthonormal.norm_eq_one e,mul_one] at l
  have h : ‖L-scaleMatrix J (unitPhase z.arg)‖ ≤ ε := by
    refine (scale_difference (scalar_cases s).1 z _).trans ?_
    rw [unitPhase_error,abs_of_nonpos (sub_nonpos.mpr bz)]
    linarith only [w,l,y]
  refine ⟨unitPhase z.arg,unitPhase_norm _,fun h' => unitPhase_real (rz h'),?_⟩
  intro x
  have i := ((L-scaleMatrix J (unitPhase z.arg)).le_opNorm (x:E)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sub_apply] at i
  have t := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (approx x) i)
  simp only [scaleMatrix,add_apply,smul_apply,one_apply_eq_self] at t
  refine t.trans ?_
  change ε*‖x‖+ε*‖x‖ ≤ δ*‖x‖
  rw [← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right d (norm_nonneg _)

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]


section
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

open Sketch.Spectrum

theorem detect_pair [FiniteDimensional ℝ F] [Nontrivial E]
    (big : 120000000 ≤ t) (scope : ProbeSpace t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (heightN t (220000*Θ.v-26000*Θ.u)) (t^(165000*Θ.v)) (invPower t 4) s' f)
    (thin : ThinFamily s' f J)
    (v : I → F) (unit : ∀ i ∈ s', ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^indexDim) (size : finrank ℝ F ≤ finrank ℝ E*t^indexDim)
    (large : 2^(finrank ℝ E*t^(220000*Θ.v-3000*Θ.u+4)) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^(165000*Θ.v)) ((f x)⁻¹*f y) ∧
      invPower t (220000*Θ.v-106000*Θ.u+2) < |⟪v x,v y⟫| := by
  by_contra! h
  apply large.not_ge
  have sh := Θ.shape
  have wide := scope.2.2.trans (Nat.log_le_self _ _)
  refine Adjustable.detect (C:=indexDim) (p:=44000*Θ.v) (i:=220000*Θ.v-106000*Θ.u)
    (z:=198000*Θ.v) (j:=220000*Θ.v-3000*Θ.u)
    (by omega) (by omega) s s' f safe thin v unit dim size
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro x hx y hy ne
  by_cases r : Resonance J (t^(165000*Θ.v)) ((f x)⁻¹*f y)
  · exact Or.inr r
  exact Or.inl (h x hx y hy ne r)

theorem detect_hit [Nontrivial E]
    (big : 120000000 ≤ t) (scope : ProbeSpace t) (s : ScalarList J K)
    (s' : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (heightN t (220000*Θ.v-26000*Θ.u)) (t^(97900*Θ.v)) (invPower t 4) s' f)
    (thin : ThinFamily s' f J) (dim : finrank ℝ E ≤ t^indexDim)
    (large : 2^(finrank ℝ E*t^(97900*Θ.v+300*Θ.u+4)) < s'.card) :
    ∃ x ∈ s', ∃ y ∈ s', x ≠ y ∧ ¬ Resonance J (t^(97900*Θ.v)) ((f x)⁻¹*f y) := by
  by_contra! h
  apply large.not_ge
  have sh := Θ.shape
  have wide := scope.2.2.trans (Nat.log_le_self _ _)
  have u : finrank ℝ ℝ ≤ finrank ℝ E*t^(97900*Θ.v+300*Θ.u) := by
    have dp : 0 < finrank ℝ E := finrank_pos
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega : 0 < t) _)
  refine Adjustable.detect (C:=indexDim) (p:=100*Θ.u) (i:=1)
    (z:=110000*Θ.v) (j:=97900*Θ.v+300*Θ.u)
    (by omega) (by omega) s s' f safe thin (fun _ => (1:ℝ)) (by intros; simp) dim u
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  exact fun x hx y hy ne => Or.inr (h x hx y hy ne)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A maximal family with no immediate returns. -/

section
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

theorem return_net [Nontrivial E] (s : ScalarList J K) (D : Finset (Rot E)) :
    ∃ A ⊆ D, ThinFamily A id J ∧ ∀ X ∈ D, ∃ Y ∈ A, 1/100 < bias J (Y⁻¹*X) := by
  let test (a : Finset (Rot E)) := ThinFamily a id J
  have ok : (D.powerset.filter test).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [test,ThinFamily]⟩⟩
  obtain ⟨a,ha,m⟩ := exists_max_image _ Finset.card ok
  obtain ⟨p,q⟩ := mem_filter.mp ha
  have r := mem_powerset.mp p
  refine ⟨a,r,q,?_⟩
  intro X x
  by_contra! low
  have h : X ∉ a := by
    intro e
    have k := low X e
    rw [inv_mul_cancel,bias,map_one,ctau_one (field_skew s).1,norm_one] at k
    norm_num at k
  have b : insert X a ∈ D.powerset.filter test := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset x r),?_⟩
    intro Y y Z z n
    rcases mem_insert.mp y with rfl|u <;> rcases mem_insert.mp z with rfl|v
    · exact (n rfl).elim
    · have g := bias_reverse s (Z⁻¹*Y)
      rw [mul_inv_rev,inv_inv] at g
      exact g.le.trans (low _ v)
    · exact low _ u
    exact q _ u _ v n
  have a₀ := m _ b
  rw [card_insert_of_notMem h] at a₀
  omega

end

/-! A uniformly separated return cluster embeds at constant resolution in the complex disc. -/

section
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

theorem return_metric [Nontrivial E] (s : ScalarList J K)
    (h : 1-bias J X ≤ 1/10^28) (k : 1-bias J Y ≤ 1/10^28) :
    separation X Y ≤ 2/10^12+‖rotTrace J X-rotTrace J Y‖ := by
  have d (V : Rot E) (b : 1-bias J V ≤ 1/10^28) :
      ‖point V-frame (scaleMatrix J (rotTrace J V))‖ ≤ 1/10^12 := by
    change ‖frame (op V)-_‖ ≤ _
    rw [← frame_sub]
    apply le_of_sq_le_sq _ (by norm_num)
    change ‖frame (deviation J V)‖^2 ≤ _
    rw [deviation_square s]
    nlinarith only [b,sq_nonneg (bias J V-1)]
  let w (U : Rot E) := frame (scaleMatrix J (rotTrace J U))
  have c : ‖w X-w Y‖ ≤ ‖rotTrace J X-rotTrace J Y‖ := by
    unfold w
    rw [← frame_sub]
    exact (frame_small _).trans (scale_difference (scalar_cases s).1 _ _)
  have a := norm_sub_le_norm_sub_add_norm_sub (point X) (w X) (point Y)
  have b := norm_sub_le_norm_sub_add_norm_sub (w X) (w Y) (point Y)
  rw [norm_sub_rev (w Y)] at b
  change ‖point X-point Y‖ ≤ _
  linarith only [a,b,c,d _ h,d _ k]

theorem return_cap [Nontrivial E] (s : ScalarList J K) (sep : HSSeparated D (1/10^11))
    (h : ∀ X ∈ D, 1-bias J (Z⁻¹*X) ≤ 1/10^28) : D.card ≤ 2^84 := by
  let u (X : Rot E) := rotTrace J (Z⁻¹*X)
  have a (X : Rot E) (_ : X ∈ D) : ‖u X‖ ≤ 1 := rotTrace_bound s _
  have b (X : Rot E) (x : X ∈ D) (Y : Rot E) (y : Y ∈ D) (n : X ≠ Y) :
      1/10^12+1/10^12 ≤ ‖u X-u Y‖ := by
    have v := return_metric s (h X x) (h Y y)
    rw [separation_left] at v
    have l : 1/10^11 < separation X Y := sep _ x _ y n
    unfold u
    linarith only [v,l]
  have g := ball_count D u (l:=42) (by norm_num : (0:ℝ) < 1/10^12) (by norm_num) a b
  rw [Complex.finrank_real_complex] at g
  exact g

end

/-! The high-bias hypothesis and its consequences for short families. -/

section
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

def HighLaw (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t (3000*Θ.u)*n), 1/100 < bias J X → 1-bias J X ≤ 1/10^28

structure FamilyRules (J : E →L[ℝ] E) (t : ℕ) (A : Finset (Rot E)) : Prop where
  first : ∀ Y ∈ A, ∀ X ∈ A, 1/100 < bias J (Y⁻¹*X) → 1-bias J (Y⁻¹*X) ≤ 1/10^28
  safe : ReturnFamily J (heightN t (220000*Θ.v-26000*Θ.u)) (t^(165000*Θ.v)) (invPower t 4) A id

omit [DecidableEq (Rot E)]

theorem FamilyRules.restrict (h : FamilyRules J t A₁) (a : A₂ ⊆ A₁) :
    FamilyRules J t A₂ :=
  ⟨fun _ u _ v => h.first _ (a u) _ (a v),fun _ u _ v => h.safe _ (a u) _ (a v)⟩

theorem FamilyRules.thin [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11)) :
    ∃ B ⊆ A₁, ThinFamily B id J ∧ A₁.card ≤ B.card*2^84 := by
  obtain ⟨A,a,b,c⟩ := return_net s A₁
  refine ⟨A,a,b,?_⟩
  let C (V : Rot E) := A₁.filter fun X => 1/100 < bias J (V⁻¹*X)
  have sub : A₁ ⊆ A.biUnion C := by
    intro X x
    obtain ⟨V,v,g⟩ := c X x
    exact mem_biUnion.mpr ⟨V,v,mem_filter.mpr ⟨x,g⟩⟩
  have f (V : Rot E) (v : V ∈ A) : (C V).card ≤ 2^84 := by
    have u : C V ⊆ A₁ := filter_subset _ _
    exact return_cap (Z:=V) s (fun _ x _ y => e _ (u x) _ (u y))
      (fun _ x => h.first V (a v) _ (u x) (mem_filter.mp x).2)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum f).trans_eq (by rw [sum_const,smul_eq_mul])

end

/-! Small changes of radius inside the chosen interval. -/

section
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

theorem move_index (big : 120000000 ≤ t) (l : 3 ≤ j) (v : j < k)
    (m : b₀ ≤ t^i₀) (o : i₀ ≤ t^2) (n : ℕ) :
    b₀*(heightN t j*n) ≤ heightN t k*n := by
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right n ?_
  refine (Nat.mul_le_mul_right _ (height_poly big m o l)).trans ?_
  rw [← sq]
  exact height_raise big v (by omega)

omit [FiniteDimensional ℝ E] in
theorem range_pair (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (l : 3 ≤ j) (v : j < k)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (y : Y ∈ normalRange D T q (heightN t j*n)) :
    X⁻¹*Y ∈ normalRange D T q (heightN t k*n) := by
  refine range_le one ?_ (range_mul one (range_inv sym x) y)
  rw [← two_mul]
  exact move_index big l v (by rw [pow_one]; omega : 2 ≤ t^1) (one_le_pow₀ (by omega)) _

end

/-! A common power range for all pairs, conditional on the high-bias dichotomy. -/

section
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

theorem Platform.mid (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (l : j ≤ (10000*Θ.u)) : heightN t j*n ≤ heightN t (220000*Θ.v-8800*Θ.u) :=
  (Nat.mul_le_mul_right n (height_le big l)).trans
    (v.1.span.trans (height_le big (by (have := Θ.shape; omega))))

theorem Platform.rules (v : Platform (relatives s B) T t n
      (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u)))
      (heightN t (2400*Θ.u)*n)) :
    FamilyRules J t G₀ := by
  have o : 1 ∈ relatives s B := rel_one z.ne
  have b := z.big
  have a (X : Rot E) (x : X ∈ G₀) (Y : Rot E) (y : Y ∈ G₀) :=
    range_pair b o (relatives_inv s B) (by (have := Θ.shape; omega) : 3 ≤ (2400*Θ.u)) (by (have := Θ.shape; omega) : (2400*Θ.u) < (2500*Θ.u))
      (u x) (u y)
  constructor
  · exact fun X x Y y => h _ (range_le o
      (Nat.mul_le_mul_right n (height_le b (by (have := Θ.shape; omega) : (2500*Θ.u) ≤ (3000*Θ.u)))) (a X x Y y))
  intro X x Y y
  have r := a X x Y y
  refine ⟨word_central z.left (in_range.mp r).1,?_⟩
  intro i i₀ hit
  have wide := z.wide
  have sh := Θ.shape
  have k : (165000*Θ.v) ≤ t^2 := by
    exact le_trans (by omega : (165000*Θ.v) ≤ t) (Nat.le_self_pow (by decide) _)
  have g := range_le o (move_index b (by (have := Θ.shape; omega) : 3 ≤ (2500*Θ.u)) (by (have := Θ.shape; omega) : (2500*Θ.u) < (3000*Θ.u))
    i₀ k n) (range_pow o r i)
  exact v.flat m z g (v.mid b (by (have := Θ.shape; omega))) (h _ g hit)

end

/-! Unit vectors for the trace restricted to the large subspace. -/

section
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

def scaledPoint (P : Submodule ℝ E) (M : E →L[ℝ] E) :=
  ‖frame P.starProjection‖⁻¹ • frame M

theorem scaled_factor (P : Submodule ℝ E) : ‖frame P.starProjection‖^2=tau P.starProjection := by
  rw [frame_square,proj_adj,proj_sq]

theorem scaled_unit (h : 0 < tau P.starProjection) (X : Rot E) :
    ‖scaledPoint P (op X*P.starProjection)‖ = 1 := by
  have d : ‖frame P.starProjection‖ ≠ 0 := fun e => by
    rw [← scaled_factor,e] at h
    norm_num at h
  rw [scaledPoint,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    frame_left,inv_mul_cancel₀ d]

theorem scaled_dot (P : Submodule ℝ E) (M N : E →L[ℝ] E) :
    ⟪scaledPoint P M,scaledPoint P N⟫ =
      (tau P.starProjection)⁻¹*⟪frame M,frame N⟫ := by
  have f {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (x y : G) (r : ℝ) :
      ⟪r⁻¹ • x,r⁻¹ • y⟫ = (r^2)⁻¹*⟪x,y⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow]
  rw [← scaled_factor]
  exact f (frame M) (frame N) _

theorem scaled_pair [Nontrivial E] (P : Submodule ℝ E) (X Y : Rot E) :
    ⟪scaledPoint P (op X*P.starProjection),scaledPoint P (op Y*P.starProjection)⟫ =
      (tau P.starProjection)⁻¹*tau (P.starProjection*op (X⁻¹*Y)) := by
  rw [scaled_dot,frame_inner,transpose_mul,proj_adj,adj_op_inv,← mul_assoc,
    tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,mul_assoc,← map_mul]

theorem scaled_square (P : Submodule ℝ E) (D : Finset (Rot E)) :
    ‖scaledPoint P (lead P D)‖^2 = (tau P.starProjection)⁻¹ * level P D := by
  rw [← real_inner_self_eq_norm_sq,scaled_dot,real_inner_self_eq_norm_sq (frame (lead P D))]
  rfl

theorem scaled_mean [Nontrivial E] (P : Submodule ℝ E) (D : Finset (Rot E)) :
    (𝔼 X ∈ D, ⟪scaledPoint P (op X*P.starProjection), scaledPoint P (lead P D)⟫)
      = ‖scaledPoint P (lead P D)‖^2 := by
  simp_rw [scaled_dot]
  rw [← Finset.mul_expect,score_center,scaled_square]

end

/-! Starting from the angular rank test, with the projected trace. -/

section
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

open Sketch.Spectrum

theorem projected_mass [Nontrivial E] (big : 120000000 ≤ t)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) : 1/2 ≤ tau P.starProjection := by
  have h := invPower_tiny (by omega : 6000001 ≤ t) (by decide : 1 ≤ 70000)
  rw [invPower,power,Nat.cast_pow] at h
  exact le_trans (by linarith only [h]) (projection_lower r (by omega))

theorem start_count {d : ℕ} (big : 120000000 ≤ t) (p : 0 < d) :
    2^(d*t^(220000*Θ.v-3000*Θ.u+4))*2^84 ≤ 2^(d*t^(220000*Θ.v-4*Θ.u-1)) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have a := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega : 0 < t)
    (by (have := Θ.shape; omega) : (220000*Θ.v-3000*Θ.u+4)+1 ≤ (220000*Θ.v-4*Θ.u-1)))
  rw [pow_succ,← mul_assoc] at a
  have l : 0 < d*t^(220000*Θ.v-3000*Θ.u+4) := Nat.mul_pos p (pow_pos (by omega) _)
  exact le_trans (by nlinarith only [l, big]) a

theorem FamilyRules.start [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (scope : ProbeSpace t) (dim : finrank ℝ E ≤ t^indexDim)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (size : 2^(finrank ℝ E*t^(220000*Θ.v-4*Θ.u-1)) < A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^(165000*Θ.v)) (X⁻¹*Y) ∧
      invPower t (220000*Θ.v-105600*Θ.u) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨B,a,b,c⟩ := h.thin s e
  have l := projected_mass big r
  have v := lt_of_lt_of_le (lt_of_le_of_lt (start_count big finrank_pos) size) c
  have u : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^indexDim := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ dim
  obtain ⟨X,x,Y,y,_,d,f⟩ := detect_pair big scope s B id (h.restrict a).safe b
    (fun U => scaledPoint P (op U*P.starProjection))
    (fun U _ => scaled_unit (lt_of_lt_of_le (by norm_num) l) U) dim u
    (Nat.lt_of_mul_lt_mul_right v)
  refine ⟨X,a x,Y,a y,d,?_⟩
  have p : 0 < tau P.starProjection := by linarith only [l]
  rw [scaled_pair,abs_mul,abs_of_pos (inv_pos.mpr p),lt_inv_mul_iff₀ p] at f
  have w : 6000001 ≤ t := by omega
  have g := invPower_gain w (by (have := Θ.shape; omega) : (220000*Θ.v-106000*Θ.u+2) < (220000*Θ.v-105600*Θ.u)) (by norm_num : (2:ℝ) ≤ 6000001)
  linarith only [g,f,mul_le_mul_of_nonneg_right l (invPower_pos w (220000*Θ.v-106000*Θ.u+2)).le]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim] {bits cap ord : ℕ}

/-! A high projected mean gives a whole clique of pairs with high projected trace. -/

section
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


open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open Sketch.Spectrum

def allCost (bits d t i : ℕ) :=
  t^(i+1)*(t^(i+1)*(2^(d*t^bits)*2^84+1)^(t^(i+1)))

omit [DecidableEq (Rot E)] in
theorem projected_clique [Nontrivial E] (big : 120000000 ≤ t) (ne : G₀.Nonempty)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (h : invPower t i₀ ≤ level P G₀)
    (l : allCost bits (finrank ℝ E) t i₀ ≤ G₀.card) :
    ∃ F ⊆ G₀, 2^(finrank ℝ E*t^bits)*2^84 < F.card ∧ ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y →
        invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  have p : 0 < tau P.starProjection := lt_of_lt_of_le (by norm_num) (projected_mass big r)
  have up := (le_abs_self _).trans ((tau_bound _).trans P.starProjection_norm_le)
  have v : 6000001 ≤ t := by omega
  have a := invPower_gain v (by omega : i₀ < i₀+1) (by norm_num : (9:ℝ) ≤ 6000001)
  have e : 8*(((t^(i₀+1):ℕ):ℝ))⁻¹ < ‖scaledPoint P (lead P G₀)‖^2 := by
    rw [scaled_square]
    change 8*invPower t (i₀+1) < _
    have c : level P G₀ ≤ (tau P.starProjection)⁻¹*level P G₀ :=
      le_mul_of_one_le_left (level_nn _ _) (one_le_inv₀ p |>.mpr up)
    linarith only [c,h,a,invPower_pos v (i₀+1)]
  obtain ⟨F,o,m,b⟩ := rich_clique ne (pow_pos (by omega : 0 < t) _)
    (fun X _ => scaled_unit p X) (scaled_mean P G₀) e l
  refine ⟨F,o,m,?_⟩
  intro X x Y y n
  have s := b _ x _ y n
  rw [scaled_square,scaled_pair,mul_div_assoc] at s
  have d := lt_of_mul_lt_mul_left s (inv_pos.mpr p).le
  exact le_trans (by linarith only [a,d,h,invPower_pos v (i₀+1)]) (le_abs_self _)

/-- A renewal step needs only separation of a thin family in this range. -/
def CanRepeat (J : E →L[ℝ] E) (t bits ord : ℕ) (A : Finset (Rot E)) : Prop :=
  ∀ B ⊆ A, ReturnFamily J (heightN t (220000*Θ.v-26000*Θ.u)) (t^(165000*Θ.v)) (invPower t 4) B id →
    ThinFamily B id J → 2^(finrank ℝ E*t^bits) < B.card →
    ∃ X ∈ B, ∃ Y ∈ B, X ≠ Y ∧ ¬ Resonance J (t^(ord+ord)) (X⁻¹*Y)

theorem FieldData.late_repeat [Nontrivial E] (a : FieldData t p s B J K η)
    (scope : ProbeSpace t) (A : Finset (Rot E)) :
    CanRepeat J t (97900*Θ.v+300*Θ.u+4) (48950*Θ.v) A := by
  intro F _ h thin large
  have sh := Θ.shape
  have big := a.big
  have r : ReturnFamily J (heightN t (220000*Θ.v-26000*Θ.u)) (t^(97900*Θ.v)) (invPower t 4) F id := by
    intro X x Y y
    have v := h X x Y y
    exact ⟨v.central,fun j l => v.flat j (l.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
  rw [show 48950*Θ.v+48950*Θ.v=97900*Θ.v by omega]
  exact detect_hit big scope a.units F id r thin a.dim large

omit [DecidableEq (Rot E)] in
theorem FamilyRules.more [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (rep : CanRepeat J t bits ord A₁)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (ne : A₁.Nonempty) (level₀ : invPower t i₀ ≤ level P A₁)
    (l : allCost bits (finrank ℝ E) t i₀ ≤ A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^(ord+ord)) (X⁻¹*Y) ∧
      invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨F,o,m,b⟩ := projected_clique big ne r level₀ l
  obtain ⟨B,u,v,w⟩ := (h.restrict o).thin s (fun _ x _ y => e _ (o x) _ (o y))
  obtain ⟨X,x,Y,y,n,f⟩ := rep B (u.trans o) (h.restrict (u.trans o)).safe v
    (Nat.lt_of_mul_lt_mul_right (m.trans_le w))
  exact ⟨X,o (u x),Y,o (u y),f,b _ (u x) _ (u y) n⟩

end

/-! The cost of the clique fits in half the initial entropy. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem clique_bill (d n : ℕ) :
    n*(n*(2^d*2^84+1)^n) ≤ 2^((d+87)*n) := by
  have a : 2^d*2^84+1 ≤ 2^(d+85) := by
    rw [← pow_add,show d+85=d+84+1 by omega,pow_succ 2 (d+84)]
    have e : 0 < 2^(d+84) := by positivity
    omega
  have e : n ≤ 2^n := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul e (Nat.mul_le_mul e (Nat.pow_le_pow_left a _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (by congr 1;ring)

theorem clique_cost {i H : ℕ} (big : 120000000 ≤ t) (p : 0 < d)
    (s : d*t^(220000*Θ.v-4*Θ.u) ≤ H) (l : bits+i+3 ≤ (220000*Θ.v-4*Θ.u)) : allCost bits d t i ≤ 2^(H/2) := by
  have b : 0 < d*t^bits := Nat.mul_pos p (pow_pos (by omega) _)
  have u : d*t^bits+87 ≤ d*t^(bits+1) := by
    rw [pow_succ t bits,← mul_assoc]
    nlinarith only [big,b]
  refine (clique_bill _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ u) (show 2 ≤ t by omega)).trans ?_
  rw [mul_assoc d,← pow_add,mul_assoc d,← pow_succ]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans s

end

/-! Short relative words with a nonzero projected signal and no early return. -/

section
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

open Sketch.Spectrum

def Signal (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E) (t n q j k o : ℕ) : Prop :=
  ∃ X ∈ normalRange D T q (heightN t j*n), ¬ Resonance J (t^(o+o)) X ∧
    invPower t k ≤ |tau (P.starProjection*op X)|

theorem Platform.signal (v : Platform (relatives s B) T t n
      (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (scope : ProbeSpace t) :
    Signal (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) 100 (220000*Θ.v-105600*Θ.u) (82500*Θ.v) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨C,u,e,w⟩ := m.initial z
  have a := (u.trans (range_letter o (m.words.trans (pow_subset_pow_right o z.short_to_law)))).trans
    (range_le o (Nat.mul_pos (height_pos t 50) v.1.pos))
  have r := v.rules m z h (a.trans (range_le o
    (Nat.mul_le_mul_right n (height_le z.big (by (have := Θ.shape; omega) : 50 ≤ (2400*Θ.u))))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.start z.units e z.big scope z.dim v.2.1.rk w
  unfold Signal
  rw [show 82500*Θ.v+82500*Θ.v=165000*Θ.v by omega]
  exact ⟨_,range_pair z.big o (relatives_inv s B) (by decide) (by decide) (a x) (a y),f,g⟩

theorem Platform.repeat_signal (v : Platform (relatives s B) T t n
      (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (rep : CanRepeat J t bits ord (normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t (2400*Θ.u)*n)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u)))
      (heightN t j*n)) (e : HSSeparated G₀ (1/10^11))
    (b : 2^(Nat.log 2 A₁.card/2) ≤ G₀.card) (l : invPower t k ≤ level P G₀)
    (kp : bits+k+3 ≤ (220000*Θ.v-4*Θ.u)) (lo : 3 ≤ j) (hi : j ≤ (2400*Θ.u)) :
    Signal (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (j+1) (k+1) ord := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r := v.rules m z h (u.trans (range_le o (Nat.mul_le_mul_right n (height_le z.big hi))))
  have rep₀ : CanRepeat J t bits ord G₀ := fun B l => rep B (l.trans (u.trans
    (range_le o (Nat.mul_le_mul_right n (height_le z.big hi)))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.more z.units e z.big rep₀ v.2.1.rk
    (card_pos.mp (lt_of_lt_of_le (by positivity) b)) l
    ((clique_cost z.big finrank_pos v.1.bits kp).trans b)
  exact ⟨_,range_pair z.big o (relatives_inv s B) lo (by omega) (u x) (u y),f,g⟩

end

/-! Keeping the actual subset of the original conjugacy class. -/

section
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

def Retain (A : Finset (Rot E)) (X : Rot E) (P : Submodule ℝ E) (t H k w : ℕ) : Prop :=
  w < k+k+1+1000 ∧ ∀ j : ℕ, k+k+1 ≤ w+(j+2) →
    ∃ C ⊆ A.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      2^(H/2) ≤ C.card ∧ invPower t (j+3) ≤ level P C

theorem Platform.retain [Nontrivial E] (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w)
    (x : X ∈ normalRange D T q (heightN t (5000*Θ.u)*n))
    (lo : k ≤ (250000*Θ.v)) (h : invPower t k ≤ |tau (P.starProjection*op X)|)
    (sub : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (far : HSSeparated G₀ (1/10^11))
    (price : A₁.card ≤ G₀.card*2^(finrank ℝ E*t^b₀)) :
    Retain A₁ X P t (Nat.log 2 A₁.card) k w := by
  obtain ⟨pair,scr,supp,factor⟩ := v
  have tp : 6000001 ≤ t := by omega
  obtain ⟨pos,a,b⟩ := pair.cards one
  have ne : G₀.Nonempty := by
    by_contra! f
    rw [f,card_empty,zero_mul] at price
    omega
  have seed := scr.seed big g one pair.small.sub sub ne lo h
  have l := (invPower_mono tp (by have := Θ.shape;omega : k+k+1 ≤ (510000*Θ.v))).trans seed
  have cost := net_recoup big pair.slow pos.ne' price
  have r := net_reserve big (show 0 < finrank ℝ E from finrank_pos) pair.bits
    (Growth.Adaptive.schedule (by omega : 2 ≤ t) (rate.bound g)).2 rate.length rate.fit
  have u := pair.conjugates big one sym x sub
  obtain ⟨C,z,d,y,_,f⟩ := projected_rounds big g one sym pair.large supp factor u far cost l
    (invPower_pos tp _).le seed (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))) r)
    (a.trans b) le_rfl
  have sep : HSSeparated C (1/10^11) := fun _ s _ t => far _ (z s) _ (z t)
  have gap := level_gap big d sep P
  refine ⟨lt_of_not_ge (fun q => odds_high tp (rate.bound g) q f gap (level_le P (card_pos.mp (by omega)))),?_⟩
  intro j p
  exact ⟨C,z.trans sub,sep,unpack_size r ((a.trans b).trans y),odds_lower tp (rate.bound g) p f⟩

end

/-! The retained set respects the shorter input scale. -/

section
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

omit [FiniteDimensional ℝ E] in
theorem RangePair.kept (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D) (lo : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t (l+1)*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t l)
  rw [mul_assoc] at h
  exact range_le one (by omega) e

def Advance (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q j w ord cap : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ (2200*Θ.u) → ∀ X ∈ normalRange D T q (heightN t l*n), LightAt X t j →
    ∀ k ≤ (250000*Θ.v), invPower t k ≤ |tau (P.starProjection*op X)| →
    w < k+k+1+1000 ∧ ∀ i, i+4 ≤ cap → k+k+1 ≤ w+(i+2) → Signal D T J P t n q (l+2) (i+4) ord

end

/-! Returning from a projected level increment to a short word. -/

section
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

theorem Platform.advance (v : Platform (relatives s B) T t n
      (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))))
    (rep : CanRepeat J t bits ord (normalRange (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (heightN t (2400*Θ.u)*n)))
    (fit : bits+cap+2 ≤ (220000*Θ.v-4*Θ.u))
    (g : ProbeSpace t) (rate : Rate b₀ w) (pay : CountAt (relatives s B) T η t j b₀) :
    Advance (relatives s B) T J P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) j w ord cap := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  have sh := Θ.shape
  intro l lo hi X x light k low u
  have a := v.1
  have f := a.span.trans (height_le z.big (by (have := Θ.shape; omega) : (220000*Θ.v-20000*Θ.u+4) ≤ (220000*Θ.v-8000*Θ.u)))
  have r := Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ (10000*Θ.u)))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ (5000*Θ.u)))) x
  obtain ⟨j₀,t₀⟩ := v.retain z.big g one sym rate y low u sub sep p
  refine ⟨j₀,?_⟩
  intro i b c
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀ i c
  exact v.repeat_signal m z h rep (a.kept z.big one sym lo x q₁) q₂ q₃ q₄
    (by omega) (by omega) (by omega)

end

end Moving
end Front
end BGT.Gap.Power.Rotations
