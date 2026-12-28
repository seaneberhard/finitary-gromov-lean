/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTraceEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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
    abel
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
    (u : b^2 ≤ 4*a^2+(tower t 26233270)⁻¹)
    (v : a ≤ 9*(tower t 26234603)⁻¹+b/25) : b ≤ (tower t 26231270)⁻¹ := by
  have l := inv_gap big (by decide : 26231270 < 26233270)
    ((by norm_num : (4:ℝ) ≤ 80000).trans (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
    (by omega : 2+1 ≤ t)
  have r := inv_const big (by decide : 26231270 < 26234603)
    (by decide) (by norm_num : (100:ℝ) ≤ 80000)
  by_contra! y
  have t₁ : a ≤ b/4 := by
    linarith only [y,r,v,inv_pos.mpr (tower_pos t 26231270)]
  have k := pow_le_pow_left₀ p t₁ 2
  have w := pow_lt_pow_left₀ y (inv_pos.mpr (tower_pos t 26231270)).le (by decide : 2 ≠ 0)
  linarith only [w,l,k,u,sq_nonneg b]

theorem external_price {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    2*(2*((d:ℝ)*(tower t 26258770)⁻¹+2*(tower t 26231270)⁻¹)+
      (tower t 26231270)⁻¹) ≤ (tower t 26198770)⁻¹ := by
  have q : (d:ℝ) ≤ tower t 26231270 := by
    simpa using dim_fee big dim (by decide : 3 < 26231270)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by decide : 26231270 < 26258770) q
  linarith only [h,inv_const big (by decide : 26198770 < 26231270)
    (by decide) (by norm_num : (14:ℝ) ≤ 80000)]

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
    (big : 120000000 ≤ t) (hl : l ≤ heightN t 26227937)
    (hk : k ≤ heightN t 26227937) :
    turnComm X Z ∈ normalRange D T q (heightN t 26231270) := by
  have r := range_act one sym x (word_inv sym y)
  rw [inv_inv] at r
  refine range_le one ?_ (range_mul one (range_inv sym x) r)
  have w := height_factor big (le_refl (heightN t 26227937)) (by decide)
    (by decide : 26227937 < 26231270) (by decide : 4 ≤ 80000)
  omega

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem external_rank (big : 120000000 ≤ t) (high : t^70479000 < finrank ℝ E)
    (rank : finrank ℝ Q ≤ t^70405000) : 10000*dR Q ≤ dR E := by
  have u : 10000*finrank ℝ Q ≤ finrank ℝ E := calc
    _ ≤ t*t^70405000 := Nat.mul_le_mul (by omega) rank
    _ = t^70405001 := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 70405001 ≤ 70479000)).trans high.le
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
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26268770)) l)
    (y : Z ∈ (relatives s B)^(k*reachField η (tower t 26268770)))
    (hl : l ≤ heightN t 26227937) (hk : k ≤ heightN t 26227937)
    (c : M*op Z=op Z*M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    commError (op X) Z ≤ (tower t 26231270)⁻¹ := by
  have a : 1 ∈ relatives s B := rel_one z.ne
  have r := range_turn a (relatives_inv s B) x y z.big hl hk
  obtain ⟨i,u,v⟩ := range_normal a r z.big le_rfl
  have e : ‖vec (offset (turnComm X Z))‖^2 ≤ dR E/10^20 := by
    rw [vec_scale,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ dR_pos.le
    have f : ‖frame (offset (turnComm X Z))‖ ≤ 2*(1/10^12) :=
      (external_gap X c).trans (by gcongr)
    exact (pow_le_pow_left₀ (norm_nonneg _) f 2).trans (by norm_num)
  have p : i ≤ heightN t 26233270 := u.trans (height_le z.big (by decide))
  have d := m.normal_spread z v p e
  unfold EnergyBound at d
  rw [vec_scale,← mul_assoc,mul_comm (4:ℝ) (dR E),mul_assoc,← mul_add] at d
  have g := (m.normal_both z (v.mono (pow_subset_pow_right a
    (window_mono z.big (by decide : 26234603 ≤ 26235270) η))) p e).1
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
    (w : Shield (relatives s B) t n (reachField η (tower t 26268770)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26268770)) l)
    (hl : l ≤ heightN t 26227937) (r : 0 < n) (k : heightN t 80000*n ≤ heightN t 26227937)
    (c : LineScalar J K M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ P.starProjection*N=N*P.starProjection ∧
      ‖(op X-N)*P.starProjection‖ ≤ (tower t 26198770)⁻¹ := by
  have f : Fixed ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26268770)))
      id (op X) (tower t 26231270)⁻¹ := by
    intro Z y
    exact m.external_comm z x y hl k (c.comm (word_central z.left y) (word_central z.right y)) h
  obtain ⟨N,L,u,v⟩ := w.scalar m z r (norm_op X) (inv_pos.mpr (tower_pos _ _)).le f
  exact ⟨N,L,u,w.central m z L,v.trans (external_price z.big z.dim)⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
