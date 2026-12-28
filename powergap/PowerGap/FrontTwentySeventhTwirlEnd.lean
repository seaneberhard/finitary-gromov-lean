/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTwirlShield

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The price of obtaining a scalar on the selected space. -/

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

theorem twirl_price {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    2*(2*((d:ℝ)*(tower t 26258770)⁻¹+2*(8*sideErr t))+8*sideErr t) ≤ (tower t 20000)⁻¹ := by
  have q : (d:ℝ) ≤ tower t 40000 := by
    simpa using dim_fee big dim (by decide : 3 < 40000)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by decide : 40000 < 26258770) q
  have w : (84:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (84:ℝ) ≤ 80000) (by omega : 0+1 ≤ t)
  unfold sideErr
  linarith only [h,inv_fee big (by decide : 20000 < 40000) w]

theorem Shield.twirl (v : Shield (relatives s B) t n (reachField η (tower t 26268770)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1)
    (g : μ.Compares ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26268770)))
      (sideErr t) (sideErr t) (sideErr t)) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧
       ‖(Front.TwentySeventh.twirl μ M-N)*P.starProjection‖ ≤ (tower t 20000)⁻¹ := by
  have ep : 0 ≤ 8*sideErr t := mul_nonneg (by norm_num) (inv_pos.mpr (tower_pos _ _)).le
  obtain ⟨N,l,d,e⟩ := v.scalar m z r (twirl_contract μ u) ep (twirl_fix u z.big g)
  exact ⟨N,l,d,e.trans (twirl_price z.big z.dim)⟩

end

/-! The scalar algebra commutes with both of the projections. -/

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

omit [DecidableEq (Rot E)] in
theorem field_project (s : ScalarList J K) (f : forbidden J K Q = Q)
    (l : LineScalar J K N) :
    Q.starProjection*N=N*Q.starProjection := by
  ext x
  change Q.starProjection (N x) = N (Q.starProjection x)
  have h := Q.starProjection_apply_mem x
  have g : N (Qᗮ.starProjection x) ∈ Qᗮ :=
    (field_free (Q:=Q) s (by rw [f];exact Qᗮ.starProjection_apply_mem x)) (l.line _)
  have e : N x = N (Q.starProjection x)+N (Qᗮ.starProjection x) := by
    rw [← map_add,starProjection_add_starProjection_orthogonal]
  rw [e,map_add,starProjection_eq_self_iff.mpr (in_field_space f h l),
    (Q.starProjection_apply_eq_zero_iff).mpr g,add_zero]

theorem Shield.central (v : Shield (relatives s B) t n q Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (l : LineScalar J K N) :
    P.starProjection*N=N*P.starProjection := by
  obtain ⟨μ,u,w⟩ := v.lift
  apply u.reduce
  rw [Law.mean,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := w i hi
  have j := word_inv (relatives_inv s B) h
  have k := field_project z.units m.field l
  rw [smul_mul_assoc,mul_smul_comm,tilted,mul_assoc,
    ← l.comm (word_central z.left j) (word_central z.right j),
    ← mul_assoc,mul_assoc (op i.2) Q.starProjection,k,← mul_assoc,
    ← l.comm (word_central z.left h) (word_central z.right h),mul_assoc N,mul_assoc N]

end

/-! Trace preservation and symmetry of the two-sided average. -/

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
theorem carry_trace (M : E →L[ℝ] E) (U : Rot E) : tau (carryOp M U) = tau M := by
  rw [carryOp,tau_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

omit [FiniteDimensional ℝ E] in
theorem twirl_trace (M : E →L[ℝ] E) (μ : Law E) : tau (twirl μ M) = tau M := by
  rw [twirl_expand]
  simp only [Law.mean,map_sum,map_smul,carry_trace,← sum_smul,μ.total,one_smul]

theorem carry_sym (h : adjoint M = M) (U : Rot E) :
    adjoint (carryOp M U) = carryOp M U := by
  have e : adjoint (op U) = op U⁻¹ := counit U
  rw [carryOp,← e,transpose_mul,transpose_mul,adjoint_adjoint,h,mul_assoc]

theorem twirl_sym (h : adjoint M = M) (μ : Law E) :
    adjoint (twirl μ M) = twirl μ M := by
  rw [twirl_expand]
  simp only [Law.mean,map_sum,map_smul,carry_sym h]

end

/-! Real parts of field scalars in traces against symmetric operators. -/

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

end

/-! Bounding the missed part of the normalized trace by relative codimension. -/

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

theorem trace_small_side (M : E →L[ℝ] E) (P : Submodule ℝ E) :
    |realTr (M*P.starProjection)| ≤ dR P*‖M‖ := by
  change |realTr ((M.comp P.subtypeL).comp P.orthogonalProjectionOnto)| ≤ _
  rw [realTr_rect]
  refine (realTr_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by unfold dR; positivity))
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (P.norm_orthogonalProjectionOnto_apply_le (M (x:E))).trans (M.le_opNorm _)

theorem corner_error [Nontrivial E] (g : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (tp : 0 < t) (M : E →L[ℝ] E) :
    |tau (M*Pᗮ.starProjection)| ≤ ((t:ℝ)^70000)⁻¹*‖M‖ := by
  have dp := dR_pos (E:=E)
  have a : dR Pᗮ*(t:ℝ)^70000 ≤ dR E := by unfold dR; exact_mod_cast g
  rw [tau_eq,abs_mul,abs_of_pos (inv_pos.mpr dp)]
  refine (mul_le_mul_of_nonneg_left (trace_small_side _ _) (inv_pos.mpr dp).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_mul_le_iff₀ dp,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact a

theorem trace_near [Nontrivial E] (g : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (tp : 0 < t) (w : ‖M*P.starProjection‖ ≤ ε) :
    |tau M| ≤ ε + ((t:ℝ)^70000)⁻¹*‖M‖ := by
  have h : tau M = tau (M*P.starProjection) + tau (M*Pᗮ.starProjection) := by
    rw [axis_orthogonal_op,mul_sub,mul_one,map_sub,add_sub_cancel]
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ((tau_bound _).trans w) (corner_error g tp M))

end

/-! Factoring the projected trace with a multiplicative dimension loss. -/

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

theorem trace_factor [Nontrivial E] (s : ScalarList J K) (l : LineScalar J K N)
    (c : P.starProjection*N=N*P.starProjection)
    (dim : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) (tp : 0 < t)
    (sym : adjoint M=M) (h : ‖M‖ ≤ 1) (u : ‖N‖ ≤ 1) (v : ‖A₀‖ ≤ 1)
    (w : ‖(A₀-N)*P.starProjection‖ ≤ ε) :
    |tau (P.starProjection*M*A₀)-tau (P.starProjection*M)*tau A₀| ≤
      2*ε+2*((t:ℝ)^70000)⁻¹*|tau (P.starProjection*M)| := by
  let a := tau (P.starProjection*M)
  have b : |a| ≤ 1 :=
    (tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans P.starProjection_norm_le))
  have d : |tau A₀-tau N| ≤ ε+((t:ℝ)^70000)⁻¹*2 := by
    rw [← map_sub]
    exact (trace_near dim tp w).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add v u).trans_eq (by norm_num))) (by positivity)))
  have e : |tau (P.starProjection*M*A₀)-a*tau N| ≤ ε := by
    rw [show a*tau N=tau (P.starProjection*M*N) from (l.product_trace s c sym (proj_adj P)).symm,
      ← map_sub,← mul_sub,tau_comm,← mul_assoc]
    exact (tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans w))
  have g : 0 ≤ ε := (norm_nonneg _).trans w
  have z : |a*tau N-a*tau A₀| ≤ ε + ((t:ℝ)^70000)⁻¹*2*|a| := by
    rw [← mul_sub,abs_mul,abs_sub_comm,mul_comm |a|]
    refine (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_of_le_one_right g b) le_rfl
  refine (abs_sub_le _ (a*tau N) _).trans ((add_le_add e z).trans ?_)
  change _ ≤ 2*ε+2*((t:ℝ)^70000)⁻¹*|a|
  exact le_of_eq (by ring)

theorem projection_lower [Nontrivial E] (dim : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (tp : 0 < t) : 1-((t:ℝ)^70000)⁻¹ ≤ tau P.starProjection := by
  have a := corner_error dim tp (1 : E →L[ℝ] E)
  rw [one_mul,axis_orthogonal_op,map_sub,tau_one,norm_one,mul_one] at a
  linarith only [(abs_le.mp a).2]

end

/-! Joint choice of a projection, a comparison law and two nested covering nets. -/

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

structure TraceFactors (μ : Law E) (P : Submodule ℝ E) (δ ε : ℝ) : Prop where
  tr : 1-δ ≤ tau P.starProjection
  mix : ∀ M N : E →L[ℝ] E, adjoint M=M → ‖M‖ ≤ 1 → ‖N‖ ≤ 1 →
    |tau (P.starProjection*M*twirl μ N)-tau (P.starProjection*M)*tau N| ≤
      2*ε+2*δ*|tau (P.starProjection*M)|

theorem Shield.factors [Nontrivial E]
    (v : Shield (relatives s B) t n (reachField η (tower t 26268770)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n)
    (g : μ.Compares ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26268770)))
      (sideErr t) (sideErr t) (sideErr t)) :
    TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹ := by
  have tp : 0 < t := by have := z.big;omega
  refine ⟨projection_lower v.rk tp,?_⟩
  intro M N sym u h
  obtain ⟨S,l,d,e⟩ := v.twirl m z r h g
  have b := trace_factor z.units l (v.central m z l) v.rk tp sym u d (twirl_contract μ h) e
  rw [twirl_trace] at b
  exact b

end

/-! Joint choice of a projection, a comparison law and two nested covering nets. -/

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

def Platform (D T : Finset (Rot E)) (t n q : ℕ) (Q P : Submodule ℝ E)
    (μ : Law E) (A C : Finset (Rot E)) : Prop :=
  RangePair D T q t n A C ∧ Shield D t n q Q P ∧
  LawWords μ D (heightN t 90000*n*q) ∧
  TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹

theorem FieldDesign.platform (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) :
    ∃ n P μ A C, expandAt t*n ≤ heightN t 26225772 ∧ Platform (relatives s B) T t n (reachField η (tower t 26268770)) Q P μ A C := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨n,A,C,small,u⟩ := m.pair z g
  let q := reachField η (tower t 26268770)
  obtain ⟨P,v⟩ := m.shield z n q
  obtain ⟨μ,w,h⟩ := side_law z.big z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 80000) (by decide : 80000 < 90000)
  have f := Shield.factors (η:=η) v m z u.pos h
  exact ⟨n,P,μ,A,C,small,u,v,w,f⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
