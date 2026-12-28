/- Growth project. Iteration of the trace estimate. Apache-2.0. -/
module
public import PowerGap.UniformAdaptive
public import PowerGap.AscentCost
public import PowerGap.FrontJoinedLaw
public import PowerGap.MeanVariance
public import PowerGap.ScoreOdds
public import PowerGap.UniformScreen

/-! A more accurate average for the short words and one spectral cut for both errors. -/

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

def earlySteps (t d : ℕ) :=
  heightN t (220000*Θ.v-25500*Θ.u)*(t^(220000*Θ.v-1)*d^2+0+1)

def earlyErr (t : ℕ) := (tower t (220000*Θ.v-25500*Θ.u))⁻¹

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem early_length {d : ℕ} (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) (n q : ℕ) :
    heightN t (3000*Θ.u)*n*q * earlySteps t d ≤ heightN t (220000*Θ.v-25000*Θ.u)*n*q := by
  have h : t^(220000*Θ.v-1)*d^2+0+1 ≤ heightN t (220000*Θ.v-25500*Θ.u) :=
    le_trans (Nat.le_mul_of_pos_left _ (height_pos t 40000))
      ((side_steps big wide dim).trans (height_le big (by (have := Θ.shape; omega))))
  have e : earlySteps t d ≤ heightN t (220000*Θ.v-25400*Θ.u) := by
    refine (Nat.mul_le_mul_left (heightN t (220000*Θ.v-25500*Θ.u)) h).trans ?_
    rw [← sq]
    exact height_raise big (by (have := Θ.shape; omega)) (by omega)
  rw [show heightN t (3000*Θ.u)*n*q*earlySteps t d=heightN t (3000*Θ.u)*earlySteps t d*n*q by ring]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul (height_le big (by (have := Θ.shape; omega) : (3000*Θ.u) ≤ (220000*Θ.v-25400*Θ.u))) e).trans ?_
  rw [← sq]
  exact height_raise big (by (have := Θ.shape; omega)) (by omega)

theorem early_law (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : finrank ℝ E ≤ t^indexDim)
    (one : 1 ∈ D) (n q : ℕ) :
    ∃ μ, LawWords μ D (heightN t (220000*Θ.v-25000*Θ.u)*n*q) ∧
      μ.Compares (D^(heightN t (3000*Θ.u)*n*q)) (earlyErr t) (earlyErr t) (earlyErr t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t (220000*Θ.v-25500*Θ.u)
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by (have := Θ.shape; omega))))
  have a : (tower t (220000*Θ.v-2))⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by (have := Θ.shape; omega)))
  have b : 1 ≤ (heightN t (220000*Θ.v-25500*Θ.u):ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=earlySteps t (finrank ℝ E)) (a:=0)
    (D^(heightN t (3000*Θ.u)*n*q)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,m⟩
  intro r hr
  obtain ⟨a,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ a).trans (early_length big wide dim n q)) v

section
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {d : ℕ}

theorem early_accuracy (big : 120000000 ≤ t) :
    2*earlyErr t+(1+earlyErr t)*(2*earlyErr t)+2*earlyErr t ≤ 8*earlyErr t := by
  have a : earlyErr t ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big (by omega : 6000001 ≤ t) _ (by (have := Θ.shape; omega))))
  have b : 0 ≤ earlyErr t := inv_nonneg.mpr (tower_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right a b]

omit Θ in
theorem broad_price (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(24*sideErr t)) ≤ (tower t 10000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big wide dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big wide dim (by decide : 3 < 20000)
    (by norm_num : (24:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(24*sideErr t))=
    (24*(d:ℝ)^2)*(tower t 20000*sideErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 10000 ≤ 20000))
  unfold sideErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  exact (mul_le_mul_of_nonneg_right k (inv_pos.mpr (tower_pos t 40000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

theorem precise_price (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(8*earlyErr t)) ≤ (tower t (220000*Θ.v-26000*Θ.u))⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big wide dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big wide dim (by decide : 3 < 20000)
    (by norm_num : (8:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(8*earlyErr t))=
    (8*(d:ℝ)^2)*(tower t 20000*earlyErr t) by ring]
  refine le_trans ?_ (inv_step big (by (have := Θ.shape; omega) : (220000*Θ.v-26000*Θ.u) ≤ (220000*Θ.v-26000*Θ.u)))
  unfold earlyErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  have q := k.trans (pow_le_pow_left₀ (tower_pos _ _).le (tower_mono h (by (have := Θ.shape; omega) : 20000 ≤ (220000*Θ.v-26000*Θ.u))) 2)
  exact (mul_le_mul_of_nonneg_right q (inv_pos.mpr (tower_pos t (220000*Θ.v-25500*Θ.u))).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by (have := Θ.shape; omega)) (by omega))

end

omit [DecidableEq (Rot E)] in
theorem screen_twice (μ : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Fixed D id (μ.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a)
    (fine : Fixed T id (μ.mean (tilted Q)) η) (cost : dR E^2*(δ⁻¹*η) ≤ b) :
    ∃ P, Screen Q P μ ∧ Fixed D id P.starProjection a ∧ Fixed T id P.starProjection b := by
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
    fixed_orthogonal ?_,fixed_orthogonal ?_⟩
  · rw [orthogonal_orthogonal,axis_rank]
    exact s
  · intro X x
    have w := h.cut (X:=op X) c gp (fix _ x)
    rw [Fintype.card_fin] at w
    exact w.trans room
  intro X x
  have w := h.cut (X:=op X) c gp (fine _ x)
  rw [Fintype.card_fin] at w
  exact w.trans cost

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

theorem twirl_price {d : ℕ} (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    2*(2*((d:ℝ)*(tower t (220000*Θ.v-1560*Θ.u))⁻¹+2*(8*sideErr t))+8*sideErr t) ≤ (tower t 20000)⁻¹ := by
  have q : (d:ℝ) ≤ tower t 40000 := by
    simpa using dim_fee big wide dim (by decide : 3 < 40000)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by (have := Θ.shape; omega) : 40000 < (220000*Θ.v-1560*Θ.u)) q
  have w : (84:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big wide dim (by decide : 3 < 20000)
      (by norm_num : (84:ℝ) ≤ 80000) (by omega : 0+1 ≤ t)
  unfold sideErr
  linarith only [h,inv_fee big (by decide : 20000 < 40000) w]

theorem Shield.twirl (v : Shield (relatives s B) t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1)
    (g : μ.Compares ((relatives s B)^(heightN t 80000*n*reachField η (tower t (220000*Θ.v-1360*Θ.u))))
      (sideErr t) (sideErr t) (sideErr t)) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧
       ‖(Front.Moving.twirl μ M-N)*P.starProjection‖ ≤ (tower t 20000)⁻¹ := by
  have ep : 0 ≤ 8*sideErr t := mul_nonneg (by norm_num) (inv_pos.mpr (tower_pos _ _)).le
  obtain ⟨N,l,d,e⟩ := v.scalar m z r (twirl_contract μ u) ep (twirl_fix u z.big g)
  exact ⟨N,l,d,e.trans (twirl_price z.big z.wide z.dim)⟩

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
    (v : Shield (relatives s B) t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n)
    (g : μ.Compares ((relatives s B)^(heightN t 80000*n*reachField η (tower t (220000*Θ.v-1360*Θ.u))))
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
    ∃ n P μ A C, expandAt t*n ≤ heightN t (220000*Θ.v-20000*Θ.u+2) ∧ Platform (relatives s B) T t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A C := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨n,A,C,small,u⟩ := m.pair z g
  let q := reachField η (tower t (220000*Θ.v-1360*Θ.u))
  obtain ⟨P,v⟩ := m.shield z n q
  obtain ⟨μ,w,h⟩ := side_law z.big z.wide z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 80000) (by decide : 80000 < 90000)
  have f := Shield.factors (η:=η) v m z u.pos h
  exact ⟨n,P,μ,A,C,small,u,v,w,f⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

/-! One projected space with two different commutator estimates. -/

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

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem stable_conjugate {μ : Law E}
    (h : ∀ i ∈ μ.atoms, commError M i.2 ≤ ε) :
    ‖μ.mean (carryOp M)-M‖ ≤ ε := by
  have e : μ.mean (carryOp M)-M =
      ∑ i ∈ μ.atoms, μ.mass i • (carryOp M i.2-M) := by
    simp only [Law.mean,smul_sub,sum_sub_distrib,← sum_smul,μ.total,one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun i => μ.mass i*ε) ?_).trans_eq ?_
  · intro i hi
    rw [norm_smul,Real.norm_of_nonneg (μ.pos i hi)]
    apply mul_le_mul_of_nonneg_left _ (μ.pos i hi)
    have u := h i hi
    rw [commError,← op_right i.2⁻¹,sub_mul,mul_assoc M,← map_mul,
      mul_inv_cancel,map_one,mul_one,norm_sub_rev] at u
    exact u
  rw [← Finset.sum_mul,μ.total,one_mul]

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem near_conjugate (h : ‖N-M‖ ≤ ε) (k : commError M X ≤ ε) : commError N X ≤ 3*ε := by
  have e : N*op X-op X*N = (N-M)*op X + (M*op X-op X*M) - op X*(N-M) := by
    rw [sub_mul,mul_sub]
    abel
  rw [commError,e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [op_right,op_left]
  unfold commError at k
  linarith only [h,k]

theorem two_averages {ν : Law E} (big : 120000000 ≤ t) (Q : Submodule ℝ E)
    (first : ν.Compares D (sideErr t) (sideErr t) (sideErr t))
    (words : ∀ i ∈ μ.atoms, i.2 ∈ D)
    (next : μ.Compares T (earlyErr t) (earlyErr t) (earlyErr t)) :
    Fixed D id ((together μ ν).mean (tilted Q)) (24*sideErr t) ∧
    Fixed T id ((together μ ν).mean (tilted Q)) (8*earlyErr t) := by
  have p : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have q : 0 ≤ earlyErr t := (inv_pos.mpr (tower_pos _ _)).le
  have g : Fixed D id (ν.mean (tilted Q)) (8*sideErr t) :=
    fun _ x => (tilted_fix Q first p p _ x).trans (side_accuracy big)
  have close := stable_conjugate (μ:=μ) (M:=ν.mean (tilted Q)) (fun i hi => g _ (words i hi))
  have key : (together μ ν).mean (tilted Q) = μ.mean (carryOp (ν.mean (tilted Q))) := by
    rw [together_eval]
    exact congrArg μ.mean (funext (fun U => carryOp_mean ν Q.starProjection U))
  rw [key]
  constructor
  · intro U h
    exact (near_conjugate close (g _ h)).trans (by linarith)
  intro U h
  exact (carryOp_fix (mean_norm ν (tilted_bound Q)) next q q U h).trans (early_accuracy big)

theorem FieldDesign.later_shield
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (n l q : ℕ)
    (apart : heightN t (220000*Θ.v-25000*Θ.u)*n ≤ l) :
    ∃ P, Shield (relatives s B) t l q Q P ∧
      Fixed ((relatives s B)^(heightN t (3000*Θ.u)*n*q)) id P.starProjection (tower t (220000*Θ.v-26000*Θ.u))⁻¹ := by
  have b := z.big
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨ν,v,f⟩ := side_law b z.wide z.dim o l q
    (by decide : 60000 ≤ 70000) (by decide : 70000 < 75000)
  obtain ⟨μ,w,e⟩ := early_law b z.wide z.dim o n q
  have small : LawWords μ (relatives s B) (heightN t 70000*l*q) := by
    intro i hi
    exact pow_subset_pow_right o (Nat.mul_le_mul_right _ (apart.trans
      (Nat.le_mul_of_pos_left l (height_pos t 70000)))) (w _ hi)
  obtain ⟨g,h⟩ := two_averages b Q f small e
  obtain ⟨u,c⟩ := broad_price b z.wide z.dim
  have d := (precise_price b z.wide z.dim).2
  obtain ⟨P,w₀,c₀,h₀⟩ := screen_twice (together μ ν) Q (inv_pos.mpr (tower_pos t 20000)) u g c h d
  refine ⟨P,⟨w₀.rank b z.high m.rank,c₀,together μ ν,w₀,?_⟩,h₀⟩
  have price : heightN t 70000*l*q+heightN t 75000*l*q ≤ heightN t 80000*l*q := by
    rw [← add_mul,← add_mul]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
    refine (Nat.add_le_add_right (height_le b (by decide : 70000 ≤ 75000)) _).trans ?_
    rw [← two_mul]
    exact height_factor b le_rfl (by decide) (by decide) (by decide)
  exact fun i hi => pow_subset_pow_right o price (together_words small v i hi)

theorem FieldDesign.second_platform
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (pn : 0 < n) (sn : expandAt t*n ≤ heightN t (220000*Θ.v-20000*Θ.u+2)) :
    ∃ l P μ A C, heightN t (220000*Θ.v-25000*Θ.u)*n ≤ l ∧
      Platform (relatives s B) T t l (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A C ∧
      Fixed ((relatives s B)^(heightN t (3000*Θ.u)*n*reachField η (tower t (220000*Θ.v-1360*Θ.u)))) id
        P.starProjection (tower t (220000*Θ.v-26000*Θ.u))⁻¹ := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨l,A,C,apart,pair⟩ := m.later_pair z g pn sn
  let q := reachField η (tower t (220000*Θ.v-1360*Θ.u))
  obtain ⟨P,v,c⟩ := m.later_shield z n l q apart
  obtain ⟨μ,w,h⟩ := side_law z.big z.wide z.dim (rel_one z.ne) l q
    (by decide : 60000 ≤ 80000) (by decide : 80000 < 90000)
  have f := Shield.factors (η:=η) v m z pair.pos h
  exact ⟨l,P,μ,A,C,apart,⟨pair,v,w,f⟩,c⟩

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

/-! Energy of the mean after restricting its domain to the large projection. -/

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

def lead (P : Submodule ℝ E) (C : Finset (Rot E)) := rotMean C*P.starProjection
def level (P : Submodule ℝ E) (C : Finset (Rot E)) := ‖frame (lead P C)‖^2

theorem lead_small (P : Submodule ℝ E) (h : A₁.Nonempty) : ‖lead P A₁‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans
    (small_rotMean h))

theorem level_nn (P : Submodule ℝ E) (C : Finset (Rot E)) : 0 ≤ level P C := sq_nonneg _

theorem level_le (P : Submodule ℝ E) (h : A₁.Nonempty) : level P A₁ ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans (lead_small P h)) 2).trans_eq (one_pow _)

theorem level_eq (P : Submodule ℝ E) (C : Finset (Rot E)) :
    level P C = tau (P.starProjection*squaredMean C) := by
  rw [level,frame_square,lead,transpose_mul,proj_adj,← mul_assoc,tau_comm _ P.starProjection,
    ← mul_assoc,← mul_assoc,proj_sq,squaredMean,mul_assoc]

theorem dot_mean (P : Submodule ℝ E) (C : Finset (Rot E)) (M : E →L[ℝ] E) :
    (𝔼 X ∈ C, ⟪frame (op X*P.starProjection),frame M⟫) =
      ⟪frame (lead P C),frame M⟫ := by
  simpa only [lead,frame_inner,transpose_mul,proj_adj,adj_op_inv] using
    mean_adjoint C P.starProjection M

theorem score_center (P : Submodule ℝ E) (C : Finset (Rot E)) :
    (𝔼 X ∈ C, ⟪frame (op X*P.starProjection),frame (lead P C)⟫) = level P C := by
  rw [dot_mean,level]
  exact real_inner_self_eq_norm_sq (frame (lead P C))

end

/-! Identities for the two cross terms before rounding. -/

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

theorem first_average (P : Submodule ℝ E) (C : Finset (Rot E)) (U X : Rot E) :
    (𝔼 Y ∈ C, ⟪frame (op X*P.starProjection),frame (shifted (lead P C) U (X*U*Y⁻¹))⟫) =
      tau (P.starProjection*carryOp (squaredMean C*P.starProjection) U) := by
  let L := lead P C * op U⁻¹
  rw [← show (𝔼 Y ∈ C, tau (P.starProjection*op U*op Y⁻¹*L)) =
      tau (P.starProjection*carryOp (squaredMean C*P.starProjection) U) by
    rw [mean_adjoint]
    simp only [L,lead,carryOp,squaredMean,mul_assoc]]
  apply expect_congr rfl
  intro Y _
  rw [frame_inner,shifted,transpose_mul,proj_adj,adj_op_inv,map_mul op,map_mul op]
  simp only [L,mul_assoc]
  rw [← mul_assoc (op X⁻¹) (op X),← map_mul op,inv_mul_cancel,map_one,one_mul]

theorem second_average (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) :
    (𝔼 X ∈ C, 𝔼 Y ∈ C,
      ⟪frame (lead P C),frame (shifted (lead P C) U (X*U*Y⁻¹))⟫) =
      tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U) := by
  let D := rotMean C
  let N := lead P C
  let L := N * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ C, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      tau (adjoint N * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ C, tau ((adjoint N * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint N * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  change (𝔼 X ∈ C, 𝔼 Y ∈ C, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) = _
  simp_rw [w]
  rw [mean_linear]
  simp only [squaredMean,carryOp,D,L,N,lead,transpose_mul,proj_adj,mul_assoc]

end

/-! The projected pair score and its exact expectation at a fixed rotation. -/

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

theorem carry_flip (P : Submodule ℝ E) (U : Rot E) (s : adjoint M = M) :
    tau (P.starProjection*carryOp (M*P.starProjection) U) =
      tau (P.starProjection*M*carryOp P.starProjection U⁻¹) := by
  rw [← tau_adj,transpose_mul,proj_adj,carryOp,transpose_mul,transpose_mul,transpose_mul,
    adj_op_inv,adj_op_inv,inv_inv,proj_adj,s,carryOp,inv_inv]
  simp only [mul_assoc]
  rw [tau_comm (op U)]
  simp only [mul_assoc]

def prediction (P : Submodule ℝ E) (C : Finset (Rot E)) (U Z X : Rot E) :=
  2*(1+level P C)*(⟪frame (op X*P.starProjection),frame (lead P C)⟫ +
    ⟪frame (op X*P.starProjection),frame (shifted (lead P C) U Z)⟫) -
    2*level P C-2*⟪frame (lead P C),frame (shifted (lead P C) U Z)⟫

def forecast (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  prediction P C U (p.1*U*p.2⁻¹) p.1

def middleValue (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) :=
  2*(1+level P C)*(level P C +
    tau (P.starProjection*squaredMean C*carryOp P.starProjection U⁻¹)) -
    2*level P C-2*tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U)

theorem forecast_exact (P : Submodule ℝ E) (h : A₁.Nonempty) (U : Rot E) :
    (𝔼 p ∈ A₁ ×ˢ A₁, forecast P A₁ U p) = middleValue P A₁ U := by
  rw [expect_product]
  simp only [forecast,prediction,expect_sub_distrib,← mul_expect,expect_add_distrib,
    expect_const h,first_average,score_center,second_average,middleValue,carry_flip P U (square_adj A₁)]

end

/-! Symmetric ratio sampling and a maximizing sample in the support. -/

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

omit [FiniteDimensional ℝ E]

def ratioMean (μ : Law E) (f : Rot E → ℝ) :=
  μ.mean fun R => μ.mean fun S => f (R*S⁻¹)

theorem ratio_sym (μ : Law E) (f : Rot E → ℝ) :
    ratioMean μ (fun X => f X⁻¹)=ratioMean μ f := by
  simp only [ratioMean,Law.mean,mul_inv_rev,inv_inv,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem ratio_trace (μ : Law E) (M N : E →L[ℝ] E) :
    ratioMean μ (fun U => tau (M*carryOp N U)) = tau (M*twirl μ N) := by
  rw [twirl_expand]
  simp only [ratioMean,Law.mean,Finset.mul_sum,mul_smul_comm,map_sum,map_smul]

theorem max_mark (μ : Law E) (f : Rot E → ℝ) :
    ∃ i ∈ μ.atoms, μ.mean f ≤ f i.2 := by
  have a : μ.atoms.Nonempty := by
    by_contra! e
    have q := μ.total
    rw [e,sum_empty] at q
    exact zero_ne_one q
  obtain ⟨i,u,p⟩ := exists_max_image μ.atoms (fun i => f i.2) a
  refine ⟨i,u,?_⟩
  rw [← μ.mean_const (f i.2),Law.mean,Law.mean]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (p j hj) (μ.pos j hj)

theorem max_pair (μ : Law E) (f : Rot E → ℝ) :
    ∃ i ∈ μ.atoms, ∃ j ∈ μ.atoms, ratioMean μ f ≤ f (i.2*j.2⁻¹) := by
  obtain ⟨i,u,e⟩ := max_mark μ (fun R => μ.mean fun S => f (R*S⁻¹))
  obtain ⟨j,v,r⟩ := max_mark μ (fun S => f (i.2*S⁻¹))
  exact ⟨i,u,j,v,e.trans r⟩

end

/-! Averaging the score over a symmetric ratio of two independent words. -/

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

omit [FiniteDimensional ℝ E] in
theorem ratio_eval (μ : Law E) (W H : Rot E → ℝ) (a : ℝ) :
    ratioMean μ (fun U => 2*(1+a)*(a+W U⁻¹)-2*a-2*H U) =
      2*(1+a)*(a+ratioMean μ W)-2*a-2*ratioMean μ H := by
  have d (w h : Rot E → ℝ) :
      μ.mean (fun U => 2*(1+a)*(a+w U)-2*a-2*h U) =
        2*(1+a)*(a+μ.mean w)-2*a-2*μ.mean h := by
    have s (f g : Rot E → ℝ) : μ.mean (fun U => f U-g U) = μ.mean f-μ.mean g := by
      simp only [Law.mean,smul_sub,sum_sub_distrib]
    have m (c : ℝ) (f : Rot E → ℝ) : μ.mean (fun U => c*f U) = c*μ.mean f := by
      simp only [Law.mean,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [s,s,m,Law.mean_add,μ.mean_const,μ.mean_const,m]
  rw [← ratio_sym μ W]
  unfold ratioMean
  simp_rw [d]

theorem ratio_exact (μ : Law E) (P : Submodule ℝ E) (C : Finset (Rot E)) :
    ratioMean μ (middleValue P C) =
      2*(1+level P C)*(level P C +
        tau (P.starProjection*squaredMean C*twirl μ P.starProjection)) -
      2*level P C-2*tau (P.starProjection*squaredMean C*twirl μ (squaredMean C*P.starProjection)) := by
  rw [← ratio_trace,← ratio_trace]
  exact ratio_eval μ (fun U => tau (P.starProjection*squaredMean C*carryOp P.starProjection U))
    (fun U => tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U)) _

end

/-! A lower bound for the projected score with a relative loss. -/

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

theorem middle_algebra {c d u v : ℝ} (h : 0 ≤ a) (l : a ≤ 1) (e : 0 ≤ ε) (p : 0 ≤ δ)
    (s : 1-δ ≤ c) (w : |u-a*c| ≤ 2*ε+2*δ*|a|) (y : |v-a*a| ≤ 2*ε+2*δ*|a|)
    (loss : 16*(δ*a+ε) ≤ d) :
    2*a*(1+a)-d ≤ 2*(1+a)*(a+u)-2*a-2*v := by
  rw [abs_of_nonneg h] at w y
  have z : a-(3*δ*a+2*ε) ≤ u := by
    linarith only [(abs_le.mp w).1,mul_le_mul_of_nonneg_left s h]
  have r := mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(1+a) by positivity)
  have q := mul_le_mul_of_nonneg_right l (show 0 ≤ 3*δ*a+2*ε by positivity)
  linarith only [r,q,e,(abs_le.mp y).2,loss]

theorem TraceFactors.lower (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ)
    (loss : 16*(δ*level P A₁+ε) ≤ b) :
    2*level P A₁*(1+level P A₁)-b ≤ ratioMean μ (middleValue P A₁) := by
  have sm := small_square h
  have s : ‖squaredMean A₁*P.starProjection‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans sm)
  have w := c.mix _ _ (square_adj A₁) sm P.starProjection_norm_le
  have y := c.mix _ _ (square_adj A₁) sm s
  rw [tau_comm (squaredMean A₁) P.starProjection] at y
  rw [← level_eq] at w y
  rw [ratio_exact]
  exact middle_algebra (level_nn _ _) (level_le _ h) e p c.tr w y loss

end

/-! The middle rotation can be taken from a controlled range of ordinary words. -/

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

omit [FiniteDimensional ℝ E] in
theorem ratio_word (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ D^(heightN t 90000*n*q)) (y : Y ∈ D^(heightN t 90000*n*q)) :
    X*Y⁻¹ ∈ D^(heightN t (7000*Θ.u)*n*q) := by
  have h := height_factor big (le_refl (heightN t 90000)) (by decide)
    (by (have := Θ.shape; omega) : 90000 < (7000*Θ.u)) (by decide : 2 ≤ 80000)
  refine pow_subset_pow_right one
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) ?_
  rw [two_mul,add_mul,add_mul,pow_add]
  exact mul_mem_mul x (word_inv sym y)

theorem middle_choice (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (w : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ) (loss : 16*(δ*level P A₁+ε) ≤ b) :
    ∃ U ∈ D^(heightN t (7000*Θ.u)*n*q),
      2*level P A₁*(1+level P A₁)-b ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ U x := by
  obtain ⟨i,u,j,v,y⟩ := max_pair μ (middleValue P A₁)
  refine ⟨_,ratio_word big one sym (w _ u) (w _ v),?_⟩
  rw [forecast_exact P h]
  exact (c.lower h e p loss).trans y

end

/-! The projected score on a rounded fibre. -/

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

omit [DecidableEq (Rot E)] in
theorem prediction_flat (A₁ : Finset (Rot E)) (U Z : Rot E) (h : A₂.Nonempty) :
    (𝔼 X ∈ A₂, prediction P A₁ U Z X) ≤ (1+level P A₁)^2*level P A₂ := by
  simp only [prediction,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,dot_mean]
  exact test_complete _ _ _ _ (shifted_norm (lead P A₁) U Z).symm

omit [DecidableEq (Rot E)] in
theorem predict_round (h : A₁.Nonempty) (p : 0 ≤ ε)
    (cl : ‖op (X*R₀*Y⁻¹)-op Z‖ ≤ ε) :
    forecast P A₁ R₀ (X,Y) ≤ prediction P A₁ R₀ Z X + 6*ε := by
  have u : ‖op X*P.starProjection‖ ≤ 1 := by rw [op_left];exact P.starProjection_norm_le
  have w := shifted_error (lead_small P h) R₀ cl u
  have v := shifted_error (lead_small P h) R₀ cl (lead_small P h)
  simp only [forecast,prediction]
  linarith only [(abs_le.mp v).1,mul_le_mul_of_nonneg_left (abs_le.mp w).2
    (show 0 ≤ 2*(1+level P A₁) by linarith only [level_nn P A₁]),
    mul_le_mul_of_nonneg_right (level_le P h) p]

theorem predict_fibre {F : Finset (Rot E × Rot E)}
    (h : A₁.Nonempty) (p : 0 ≤ ε)
    (ne : F.Nonempty) (inj : Set.InjOn Prod.fst (↑F : Set (Rot E × Rot E)))
    (close : ∀ x ∈ F, ‖op (x.1*R₀*x.2⁻¹)-op Z‖ ≤ ε) :
    (𝔼 x ∈ F, forecast P A₁ R₀ x) ≤ (1+level P A₁)^2*level P (F.image Prod.fst)+6*ε := by
  have q := prediction_flat (P:=P) A₁ R₀ Z (ne.image Prod.fst)
  rw [expect_image inj] at q
  refine (expect_le_expect (s := F) (g := fun x => prediction P A₁ R₀ Z x.1+6*ε)
    (fun x e => predict_round h p (close x e))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add q le_rfl

end

/-! A rounded product is indexed by the net for the normal range. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem forecast_bucket (far : HSSeparated A₁ σ) (fine : 2*δ ≤ σ)
    (p : δ ≤ ε)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹) - op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E) :
    (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ ∧
    ((bucket A₁ g₁ Z).image Prod.fst).card = (bucket A₁ g₁ Z).card ∧
    ((bucket A₁ g₁ Z).Nonempty → (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤
      (1+level P A₁)^2*level P ((bucket A₁ g₁ Z).image Prod.fst) + 6*ε) := by
  have sub : bucket A₁ g₁ Z ⊆ A₁ ×ˢ A₁ := filter_subset _ _
  have z : ∀ x ∈ bucket A₁ g₁ Z, ‖op (x.1*R₀*x.2⁻¹) - op (Z*R₀)‖ ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
  have inj := round_injective (a:=A₁) (r:=σ) far fine R₀ (Z*R₀) sub
    (fun x hx => (separation_le _ _).trans (z x hx))
  have e : (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have ep := (norm_nonneg _).trans ((z x w).trans p)
  exact predict_fibre ⟨x.1,(mem_product.mp (sub w)).1⟩ ep ⟨x,w⟩ inj
    (fun i y => (z i y).trans p)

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

/-! Keeping a large fibre at a controlled cost in the projected energy. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem forecast_large (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E)
    (ne : (bucket A₁ g₁ Z).Nonempty) :
    (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤ 10 := by
  have w : (1+level P A₁)^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (by linarith [level_nn P A₁])
      (show 1+level P A₁ ≤ 2 by linarith only [level_le P h]) 2).trans
    norm_num
  have r := level_le P (ne.image (Prod.fst : Rot E × Rot E → Rot E))
  exact ((forecast_bucket (P:=P) far fine p cl Z).2.2 ne).trans (by
    linarith only [w,mul_le_mul_of_nonneg_left r (sq_nonneg (1+level P A₁)),e])

theorem forecast_gain {G W : ℕ} (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1) (ep : 0 < ε)
    (start : 10*ε ≤ level P A₁)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ)
    (into : ∀ x ∈ A₁ ×ˢ A₁, g₁ x ∈ A₂)
    (pos : 0 < W) (budget : A₂.card^2 ≤ G*(A₁ ×ˢ A₁).card) (pay : 10*G/W ≤ 10*ε)
    (mix : 2*level P A₁*(1+level P A₁)-ε ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ W*C.card ∧
      2*level P A₁*(1+level P A₁)-19*ε < (1+level P A₁)^2*level P C := by
  let y := 2*level P A₁*(1+level P A₁)-13*ε
  have yp : 0 ≤ y := by unfold y; nlinarith only [ep,start,sq_nonneg (level P A₁)]
  have m : y+10*G/W < 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x := by
    unfold y
    linarith only [pay,mix,ep]
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into pos budget yp
    (fun Z _ => forecast_large h far fine p e cl Z) m
  obtain ⟨sub,card,ub⟩ := forecast_bucket (P:=P) far fine p cl Z
  refine ⟨(bucket A₁ g₁ Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp]

end

/-! Rounding a pair at the expanded net using the ordinary word bound. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

omit [FiniteDimensional ℝ E]

theorem within_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (u : R₀ ∈ D^(heightN t (7000*Θ.u)*n*q))
    (x : X ∈ normalRange D T q (heightN t (6000*Θ.u)*n))
    (y : Y ∈ normalRange D T q (heightN t (6000*Θ.u)*n)) :
    X*R₀*Y⁻¹*R₀⁻¹ ∈ normalRange D T q (expandAt t*n) := by
  have v := range_mul one x (range_act one sym (range_inv sym y) u)
  rw [mul_assoc X R₀, mul_assoc X]
  have b := Nat.mul_le_mul_right n (height_le big (by (have := Θ.shape; omega) : (6000*Θ.u) ≤ (7000*Θ.u)))
  have c := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t (7000*Θ.u)))
    (by (have := Θ.shape; omega)) (by (have := Θ.shape; omega) : (7000*Θ.u) < (10000*Θ.u)) (by decide : 4 ≤ 80000))
  rw [mul_assoc] at c
  exact range_le one (by unfold expandAt;omega) v

theorem round_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (w : A₁ ⊆ normalRange D T q (heightN t (6000*Θ.u)*n))
    (u : R₀ ∈ D^(heightN t (7000*Θ.u)*n*q)) :
    ∃ f : Rot E × Rot E → Rot E, (∀ x ∈ A₁ ×ˢ A₁, f x ∈ A₂) ∧
      ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (f x*R₀)‖ ≤ 2*gridTheta t := by
  have h (x : Rot E × Rot E) (v : x ∈ A₁ ×ˢ A₁) :=
    net.cover _ (within_window big one sym u (w (mem_product.mp v).1) (w (mem_product.mp v).2))
  choose! f m d using h
  refine ⟨f,m,fun x hx => ?_⟩
  have b := d x hx
  rw [← ud.right R₀,mul_assoc _ R₀⁻¹,inv_mul_cancel,mul_one] at b
  exact b

end

/-! The additive precision and the price of discarded fibres. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem energy_precision (big : 120000000 ≤ t) (scope : ProbeSpace t) :
    (tower t 4)⁻¹ ≤ invPower t (540000*Θ.v) := by
  have l := scope.width
  have sh := Θ.shape
  have q : power t (540000*Θ.v) ≤ tower t 4 := by
    exact poly_under big le_rfl ((by omega : (540000*Θ.v) ≤ t).trans (Nat.le_self_pow (by decide) t))
      (by decide)
  exact inv_anti₀ (power_pos (by omega) _) q

theorem energy_pay (big : 120000000 ≤ t) (scope : ProbeSpace t) (k : ℕ)
    (le : invPower t (540000*Θ.v) ≤ ε) :
    10*((2^(2*k) : ℕ):ℝ)/((2^(2*k+t^4) : ℕ):ℝ) ≤ 10*ε := by
  rw [pow_add,Nat.cast_mul,div_mul_eq_div_div,mul_div_cancel_right₀ _
    (by positivity : ((2^(2*k) : ℕ):ℝ) ≠ 0),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (energy_precision big scope).trans le

theorem energy_noise (big : 120000000 ≤ t) (scope : ProbeSpace t) :
    32*(tower t 20000)⁻¹ ≤ invPower t (540000*Θ.v) ∧
    2*gridTheta t ≤ invPower t (540000*Θ.v) := by
  have p := tower_big (by omega : 6000001 ≤ t) 4 (by decide)
  exact ⟨(inv_fee big (by decide : 4 < 20000) (by linarith only [p])).trans (energy_precision big scope),
    (inv_fee big (by (have := Θ.shape; omega) : 4 < (220000*Θ.v-9400*Θ.u)) (by linarith only [p])).trans (energy_precision big scope)⟩

end

/-! A scale proportional to the current score covers all error terms. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def scoreFee (t : ℕ) (a : ℝ) := a*invPower t 20000

theorem score_values (big : 120000000 ≤ t) (scope : ProbeSpace t) (low : invPower t (510000*Θ.v) ≤ a)
    (hi : a ≤ 1) :
    0 < scoreFee t a ∧ scoreFee t a ≤ 1 ∧ 10*scoreFee t a ≤ a ∧
    invPower t (540000*Θ.v) ≤ scoreFee t a ∧ 2*gridTheta t ≤ scoreFee t a ∧
    16*(invPower t 70000*a+(tower t 20000)⁻¹) ≤ scoreFee t a ∧
    320000*scoreFee t a ≤ a*invPower t 1000 := by
  have h : 6000001 ≤ t := by omega
  have ap := (invPower_pos h _).trans_le low
  have p := invPower_pos h 20000
  have l : invPower t (540000*Θ.v) ≤ a*invPower t 20000 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low p.le)
    rw [invPower_mul];exact invPower_mono h (by (have := Θ.shape; omega))
  have m : 10*(a*invPower t 20000) ≤ a := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right ap.le
      (by linarith only [invPower_tiny h (by decide : 1 ≤ 20000)])
  obtain ⟨c,d⟩ := energy_noise big scope
  unfold scoreFee
  refine ⟨mul_pos ap p,by linarith only [m,hi],m,l,d.trans l,?_,?_⟩
  · have e := invPower_gain h (by decide : 20000 < 70000)
      (by norm_num : (32:ℝ) ≤ 6000001)
    linarith only [mul_le_mul_of_nonneg_left e ap.le,c.trans l]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (invPower_gain h (by decide) (by norm_num)) ap.le

end

/-! The one-step increase in odds using the two nets and the common projection. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem ascend_projected (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t (6000*Θ.u)*n)) (ne : A₁.Nonempty)
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t (510000*Θ.v) ≤ level P A₁)
    (gap : invPower t 1000 < 1-level P A₁) (odds : b*(1-level P A₁) ≤ level P A₁) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ 2^(2*k+t^4)*C.card ∧
      level P A₁ ≤ level P C ∧ (2-Growth.Adaptive.loss t)*b*(1-level P C) ≤ level P C := by
  obtain ⟨ep,le,st,d,f,loss,_⟩ := score_values big g low (level_le P ne)
  have z := grid_fit big g
  have r : 2*(2*gridTheta t) ≤ 1/10^11 := by linarith only [z.1]
  have pp : 0 ≤ (tower t 20000)⁻¹ := (inv_pos.mpr (tower_pos _ _)).le
  simp only [invPower,power,Nat.cast_pow] at loss
  obtain ⟨U,u,l⟩ := middle_choice big one sym law c ne pp (by positivity) loss
  obtain ⟨a,into,cl⟩ := round_window big one sym net w u
  have j : A₂.card^2 ≤ 2^(2*k)*(A₁ ×ˢ A₁).card := by
    rw [card_product,two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq A₂.card).le.trans (Nat.mul_le_mul cost cost)
  obtain ⟨C,v,s,p,y⟩ := forecast_gain ne far r f le ep st cl into
    (by positivity) j (energy_pay big g k d) l
  have xp := (invPower_pos (by omega : 6000001 ≤ t) 1000).trans gap
  have ht : 2 ≤ t := by omega
  have fee : 19*scoreFee t (level P A₁) ≤ Growth.Adaptive.loss t*level P A₁*(1-level P A₁) := by
    have sm : ((t:ℝ)^1000)⁻¹ ≤ 1-level P A₁ := by simpa [invPower,power] using gap.le
    simpa [scoreFee,invPower,power] using Growth.Adaptive.fee (by omega : 19 ≤ t) (level_nn P A₁) sm
  obtain ⟨op,ol,_⟩ := Growth.Adaptive.low ht
  exact ⟨C,v,s,p,Growth.Adaptive.advance (level_nn _ _) (by linarith only [xp]) (level_le _ s)
    ep.le op ol fee y odds⟩

end

/-! Uniformly separated sets with at least three words retain variance. -/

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

theorem level_mean (P : Submodule ℝ E) (A₁ : Finset (Rot E)) : level P A₁ ≤ meanScore A₁ := by
  rw [level,meanScore,lead,frame,frame,norm_smul,norm_smul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (vec_right_contraction _ P.starProjection_norm_le) (norm_nonneg _)) _

theorem level_gap [Nontrivial E] (big : 120000000 ≤ t)
    (sz : 3 ≤ A₁.card) (far : HSSeparated A₁ (1/10^11)) (P : Submodule ℝ E) :
    invPower t 1000 < 1-level P A₁ := by
  by_contra! u
  have h : (10000000:ℝ) ≤ t := by exact_mod_cast (by omega : 10000000 ≤ t)
  have d : (10:ℝ)^28 ≤ power t 1000 := by
    refine le_trans ?_ (power_mono (by omega) (by decide : 4 ≤ 1000))
    rw [power,Nat.cast_pow]
    exact le_trans (by norm_num : (10:ℝ)^28 ≤ 10000000^4)
      (pow_le_pow_left₀ (by norm_num) h _)
  have b := inv_anti₀ (by norm_num : (0:ℝ) < 10^28) d
  have z : 1-meanScore A₁ ≤ (1/10^11)^2/32 := by
    change invPower t 1000 ≤ _ at b
    linarith only [level_mean P A₁,b,u]
  obtain ⟨C,w,s,k⟩ := half_diameter (card_pos.mp (by omega)) (by norm_num) z
  have e : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro X x Y y
    by_contra ne
    exact (far X (w x) Y (w y) ne).not_ge ((k X x Y y).trans (by norm_num))
  omega

end

/-! The number of words survives every intermediate doubling of the loss. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem charge_bound (p : m ≤ j) :
    charges t k m ≤ 2^j*(k+t^4) := by
  have s := charges_id t k m
  exact (Nat.le.intro s).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p))

theorem charge_three (room : 2^j*(k+t^4)+2 ≤ H) (p : m ≤ j)
    (size : 2^H ≤ n) (cost : n ≤ 2^charges t k m*l) :
    3 ≤ l := by
  have b := charge_bound (k:=k) (t:=t) p
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k m+2 ≤ H by omega)).trans (size.trans cost)
  rw [pow_add] at a
  exact le_trans (by decide : 3 ≤ 2^2) (Nat.le_of_mul_le_mul_left a (by positivity))

end

/-! Ascent of the projected score through a prescribed number of rounds. -/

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
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem projected_rounds [Nontrivial E] (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t (6000*Θ.u)*n))
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t (510000*Θ.v) ≤ level P A₁) (a₀ : 0 ≤ b) (start : b ≤ level P A₁)
    (room : 2^j*(k+t^4)+2 ≤ H) (size : 2^H ≤ A₂.card) (p : l ≤ j) :
    ∃ C ⊆ A₁, 3 ≤ C.card ∧ A₂.card ≤ 2^charges t k l*C.card ∧
      level P A₁ ≤ level P C ∧ ((2-Growth.Adaptive.loss t)^l*b)*(1-level P C) ≤ level P C := by
  induction l with
  | zero =>
    refine ⟨A₁,Subset.rfl,charge_three room p size cost,cost,le_rfl,?_⟩
    rw [pow_zero,one_mul]
    exact (mul_le_of_le_one_right a₀ (sub_le_self _ (level_nn _ _))).trans start
  | succ i ih =>
    obtain ⟨C,u,sz,k₁,l₁,y⟩ := ih (by omega)
    have sep : HSSeparated C (1/10^11) := fun _ x _ z => far _ (u x) _ (u z)
    obtain ⟨F,f,_,k₂,l₂,o⟩ := ascend_projected big g one sym net law c (u.trans w)
      (card_pos.mp (by omega)) sep k₁ (low.trans l₁) (level_gap big sz sep P) y
    rw [← charges] at k₂
    refine ⟨F,f.trans u,charge_three room p size k₂,k₂,l₁.trans l₂,?_⟩
    rw [pow_succ',mul_assoc _ _ b]
    exact o

end

/-! Charging relative to the actual size of the net. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def netPay (t H d k : ℕ) := H/testCount t+1+d*t^k

theorem net_recoup (big : 120000000 ≤ t)
    (slow : testCount t*Nat.log 2 x ≤ (testCount t+1)*Nat.log 2 y)
    (ne : y ≠ 0) (pr : y ≤ z*2^(d*t^k)) : x ≤ 2^netPay t (Nat.log 2 y) d k*z := by
  have tp : 0 < testCount t := by unfold testCount; positivity
  have b := Nat.mod_add_div (Nat.log 2 y) (testCount t)
  have f := Nat.mod_lt (Nat.log 2 y) tp
  have r : Nat.log 2 x ≤ Nat.log 2 y+Nat.log 2 y/testCount t := by
    by_contra! e
    have h := Nat.mul_le_mul_left (testCount t) (Nat.succ_le_of_lt e)
    rw [add_mul,one_mul] at slow
    rw [Nat.succ_eq_add_one,mul_add,mul_one,mul_add] at h
    omega
  have g : x ≤ 2^(Nat.log 2 x+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  refine g.trans ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right r 1)).trans ?_)
  rw [netPay,add_assoc (Nat.log 2 y),pow_add,pow_add _ _ (d*t^k)]
  have a := Nat.pow_log_le_self 2 ne
  exact (Nat.mul_le_mul_right _ (a.trans pr)).trans_eq (by ring)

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

/-! Room for the repeated doubling of bit losses in each of the two numerical cases. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem net_reserve (big : 120000000 ≤ t) (dp : 0 < d)
    (bits : d*t^(220000*Θ.v-4*Θ.u) ≤ H) (h : 2^n ≤ t^z)
    (length : z+1 ≤ (220000*Θ.v-30000*Θ.u)) (fit : z+k+1 ≤ (220000*Θ.v-4*Θ.u)) :
    2*(2^n*(netPay t H d k+t^4)+2) ≤ H := by
  have tp : 0 < t := by omega
  have sh := Θ.shape
  have a : t*(2^n*(H/testCount t)) ≤ H := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ ?_).trans (Nat.mul_div_le H (testCount t))
    unfold testCount
    exact (Nat.mul_le_mul_left _ h).trans (by rw [← pow_succ'];exact Nat.pow_le_pow_right tp length)
  have b : t*(2^n*(d*t^k)) ≤ H := by
    rw [show t*(2^n*(d*t^k))=d*(t*(2^n*t^k)) by ring]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp fit)).trans bits
  have c : t*(2^n*t^4) ≤ H := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.pow_le_pow_right tp (by omega)).trans ((Nat.le_mul_of_pos_left _ dp).trans bits)
  have q : 1 ≤ t^4 := pow_pos tp _
  have w := Nat.mul_le_mul_left (2^n) q
  rw [mul_one] at w
  have e : 1 ≤ 2^n := pow_pos (by decide : 0 < (2:ℕ)) n
  have l (x : ℕ) (p : t*x ≤ H) : 16*x ≤ H :=
    (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans p
  have A := l _ a
  have B := l _ b
  have C := l _ c
  rw [netPay,mul_add (2^n),mul_add (2^n),mul_add (2^n),mul_one]
  omega

end

/-! The smaller net supplies a lower bound for both cardinalities. -/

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
theorem RangePair.cards (g : RangePair D T q t n A₁ A₂) (one : 1 ∈ D) :
    0 < A₁.card ∧ 2^Nat.log 2 A₁.card ≤ A₁.card ∧ A₁.card ≤ A₂.card := by
  have h := g.small.positive ⟨1,range_one one _ _ _⟩
  have w : n ≤ expandAt t*n := Nat.le_mul_of_pos_left n (height_pos _ _)
  exact ⟨h,Nat.pow_log_le_self 2 h.ne',g.large.bound _ (g.small.sub.trans
    (range_le one w)) g.small.sep⟩

omit [FiniteDimensional ℝ E] in
theorem unpack_size {z : ℕ} (p : 2*(2^j*(k+t^4)+2) ≤ H)
    (c : 2^H ≤ 2^charges t k j*z) : 2^(H/2) ≤ z := by
  have a := charge_bound (k:=k) (t:=t) (le_refl j)
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k j+H/2 ≤ H by omega)).trans c
  rw [pow_add] at b
  exact Nat.le_of_mul_le_mul_left b (by positivity)

end

/-! An almost invariant projection retains the seed trace on all short conjugates. -/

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

theorem projected_turn (k : commError P.starProjection Y ≤ a) (X : Rot E) :
    |tau (P.starProjection*op (Y*X*Y⁻¹))-tau (P.starProjection*op X)| ≤ a := by
  have e : tau (P.starProjection*op (Y*X*Y⁻¹)) - tau (P.starProjection*op X) =
      tau ((P.starProjection*op Y-op Y*P.starProjection)*op X*op Y⁻¹) := by
    rw [sub_mul,sub_mul,map_sub,map_mul op,map_mul op,← mul_assoc,← mul_assoc,
      mul_assoc (op Y) P.starProjection,mul_assoc (op Y),tau_comm (op Y),mul_assoc _ (op Y⁻¹) (op Y),
      ← map_mul op Y⁻¹ Y,inv_mul_cancel,map_one,mul_one]
  rw [e]
  refine (tau_bound _).trans ?_
  rw [op_right,op_right]
  exact k

theorem projected_mean [Nontrivial E] (h : A₁.Nonempty)
    (c : ∀ Y ∈ A₁, |tau (P.starProjection*op Y)-b| ≤ ε) :
    |b| ≤ ‖frame (lead P A₁)‖+ε := by
  have l := expect_le (s:=A₁) h (fun U u => (abs_le.mp (c U u)).2)
  have r := le_expect (s:=A₁) h (fun U u => (abs_le.mp (c U u)).1)
  have d : (𝔼 U ∈ A₁, tau (P.starProjection*op U)) = tau (lead P A₁) := by
    simpa only [mul_one,lead,tau_comm (rotMean A₁)] using mean_linear A₁ P.starProjection 1
  rw [expect_sub_distrib,expect_const h,d] at l r
  have j := inner_estimate (frame (lead P A₁)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  exact abs_le.mpr ⟨by linarith only [l,(abs_le.mp j).1],by linarith only [r,(abs_le.mp j).2]⟩

end

/-! The initial energy of any nonempty set of the chosen conjugates. -/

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

theorem seed_algebra (big : 120000000 ≤ t) (scope : ProbeSpace t) (lo : k ≤ (250000*Θ.v))
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) : invPower t (k+k+1) ≤ a^2 := by
  have g : 6000001 ≤ t := by omega
  have u : (tower t 10000)⁻¹ ≤ invPower t (540000*Θ.v) :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big scope)
  have v := invPower_gain g (by have := Θ.shape;omega : k < (540000*Θ.v)) (by norm_num : (2:ℝ) ≤ 6000001)
  have w := invPower_gain g (by omega : k+k < k+k+1) (by norm_num : (4:ℝ) ≤ 6000001)
  rw [← invPower_mul t k k] at w
  have e : invPower t k ≤ 2*a := by linarith only [u,h,v]
  linarith only [w,pow_le_pow_left₀ (invPower_pos g _).le e 2]

theorem Shield.seed [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (scope : ProbeSpace t) (one : 1 ∈ D)
    (u : A₁ ⊆ normalRange D T q n)
    (r : A₂ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (ne : A₂.Nonempty)
    (lo : k ≤ (250000*Θ.v)) (h : invPower t k ≤ |tau (P.starProjection*op X)|) :
    invPower t (k+k+1) ≤ level P A₂ := by
  have b : n*q ≤ heightN t 70000*n*q :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (height_pos _ _))
  refine seed_algebra big scope lo (h.trans (projected_mean ne ?_))
  intro Y y
  obtain ⟨U,p,rfl⟩ := mem_image.mp (r y)
  have e := pow_subset_pow_right one b (in_range.mp (u p)).1
  exact projected_turn (v.fix U e) X

end

/-! The length, bit cost and number of doubling steps used for each scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure Rate (b h : ℕ) : Prop where
  length : h+2+1 ≤ 220000*Θ.v-30000*Θ.u
  fit : h+2+b+1 ≤ 220000*Θ.v-4*Θ.u

theorem Funds.rate {h : ℕ} (p : Funds j h) : Rate (price h) h := by
  have sh := Θ.shape
  unfold price
  rcases p with ⟨_,rfl⟩|⟨lo,hi,s⟩
  · unfold Growth.Uniform.fast
    constructor <;> omega
  unfold Growth.Uniform.flex at s
  constructor <;> omega

theorem Rate.bound {b₀ : ℕ} (r : Rate b₀ w) (scope : ProbeSpace t) : w+2 ≤ t := by
  have q := r.length
  have b := scope.width
  have := Θ.shape
  omega

theorem price_gain (big : 6000001 ≤ t) (le : w+2 ≤ t) :
    power t w < (2-Growth.Adaptive.loss t)^Growth.Adaptive.rounds t w := by
  simpa only [power,Nat.cast_pow] using (Growth.Adaptive.schedule (by omega : 2 ≤ t) le).1

theorem odds_high (big : 6000001 ≤ t) (le : w+2 ≤ t)
    (fit : n+1000 ≤ w)
    (gain : ((2-Growth.Adaptive.loss t)^Growth.Adaptive.rounds t w*invPower t n)*(1-a) ≤ a)
    (gap : invPower t 1000 < 1-a) (hi : a ≤ 1) : False := by
  have e : power t (n+1000) < (2-Growth.Adaptive.loss t)^Growth.Adaptive.rounds t w :=
    (power_mono big fit).trans_lt (price_gain big le)
  have v := mul_lt_mul e gap.le (invPower_pos big 1000) ((power_pos big (n+1000)).le.trans e.le)
  have k := mul_lt_mul_of_pos_right v (invPower_pos big n)
  have u : power t (n+1000)*invPower t 1000*invPower t n=1 := by
    rw [mul_assoc,mul_comm (invPower t 1000),invPower_mul,invPower,
      mul_inv_cancel₀ (power_pos big _).ne']
  linarith only [k,hi,gain,u]

theorem odds_lower (big : 6000001 ≤ t) {x : ℝ} {w ℓ s : ℕ} (le : w+2 ≤ t)
    (fit : s ≤ w+(ℓ+2))
    (gain : ((2-Growth.Adaptive.loss t)^Growth.Adaptive.rounds t w*invPower t s)*(1-x) ≤ x) :
    invPower t (ℓ+3) ≤ x := by
  have r : invPower t (ℓ+2) ≤ (2-Growth.Adaptive.loss t)^Growth.Adaptive.rounds t w*invPower t s := by
    refine le_trans ?_ (mul_le_mul (price_gain big le).le (invPower_mono big fit)
      (invPower_pos big _).le ((power_pos big _).le.trans (price_gain big le).le))
    rw [invPower,invPower,← power_mul t w (ℓ+2),mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by omega)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big (ℓ+2)).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by omega : ℓ+2 < ℓ+3) (by norm_num : (2:ℝ) ≤ 6000001)]

end

/-! Large separated families and the alternatives after projected ascent. -/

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

def Packet (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j : ℕ) : Prop :=
  ∃ C, C ⊆ normalRange D T q (heightN t (6000*Θ.u)*n) ∧ HSSeparated C (1/10^11) ∧
    2^(H/2) ≤ C.card ∧ invPower t j ≤ level P C

def Boost (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H k w : ℕ) : Prop :=
  w < k+k+1+1000 ∧
  ∀ j : ℕ, k+k+1 ≤ w+(j+2) → Packet D T P t n q H (j+3)

omit [FiniteDimensional ℝ E] in
theorem RangePair.conjugates (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q (heightN t (5000*Θ.u)*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t (6000*Θ.u)*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t (5000*Θ.u))) (by (have := Θ.shape; omega))
    (by (have := Θ.shape; omega) : (5000*Θ.u) < (6000*Θ.u)) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t (5000*Θ.u))
  rw [mul_assoc] at h
  exact range_le one (by omega) e

end

/-! A quantitative energy increment from a well-separated set of conjugates. -/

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

theorem Platform.boost [Nontrivial E] (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w)
    (x : X ∈ normalRange D T q (heightN t (5000*Θ.u)*n))
    (lo : k ≤ (250000*Θ.v)) (h : invPower t k ≤ |tau (P.starProjection*op X)|)
    (sub : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (far : HSSeparated G₀ (1/10^11))
    (price : A₁.card ≤ G₀.card*2^(finrank ℝ E*t^b₀)) :
    Boost D T P t n q (Nat.log 2 A₁.card) k w := by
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
  exact ⟨C,z.trans u,sep,unpack_size r ((a.trans b).trans y),odds_lower tp (rate.bound g) p f⟩

end

/-! The conjugate count supplies the input to the ascent with no other price. -/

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

def Amplify (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j w : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t (5000*Θ.u)*n), LightAt X t j →
    ∀ k ≤ (250000*Θ.v), invPower t k ≤ |tau (P.starProjection*op X)| → Boost D T P t n q H k w

theorem Platform.amplify [Nontrivial E]
    (v : Platform D T t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w)
    (pay : CountAt D T η t j b₀) :
    Amplify D T P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (Nat.log 2 A₁.card) j w := by
  intro X x l k lo h
  have a := v.1
  have z := a.span.trans (height_le big (by (have := Θ.shape; omega) : (220000*Θ.v-20000*Θ.u+4) ≤ (220000*Θ.v-8000*Θ.u)))
  have r := Nat.mul_le_mul_right n (height_le big (by (have := Θ.shape; omega) : (5000*Θ.u) ≤ (10000*Θ.u)))
  have u : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X l (range_normal one x big (r.trans z)) A₁
    (fun _ b => range_normal one (a.small.sub b) big (u.trans z)) a.small.sep
  exact v.boost big g one sym rate x lo h sub sep p

end

/-! Trace amplification at both lengths in the same range and on the same projection. -/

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

theorem FieldDesign.budgeted (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (scope : ProbeSpace t)
    (cp : Growth.Uniform.AllGrids Θ.u Θ.v t)
    (v : Platform (relatives s B) T t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P μ A₁ A₂)
    (f : Funds j w) :
    Amplify (relatives s B) T P t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) (Nat.log 2 A₁.card) j w := by
  have : Nontrivial E := Module.finrank_pos_iff.mp ((Nat.zero_le _).trans_lt z.high)
  exact v.amplify z.big scope (rel_one z.ne) (relatives_inv s B) f.rate (m.count z scope cp f)

theorem Amplify.excludes (g : Amplify D T P t n q H j w)
    (x : X ∈ normalRange D T q (heightN t (5000*Θ.u)*n)) (l : LightAt X t j)
    (lo : k ≤ (250000*Θ.v)) (b : k+k+1+1000 ≤ w) :
    |tau (P.starProjection*op X)| < invPower t k :=
  lt_of_not_ge fun h => b.not_gt (g X x l k lo h).1

end

end Moving
end Front
end BGT.Gap.Power.Rotations
