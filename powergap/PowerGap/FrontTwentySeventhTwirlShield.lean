/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSeedScreen

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The two-sided conjugation operator for arbitrary contractions. -/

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

def carryOp (M : E →L[ℝ] E) (U : Rot E) : E →L[ℝ] E :=
  op U*M*op U⁻¹

omit [FiniteDimensional ℝ E] in
theorem carryOp_bound (a : ‖M‖ ≤ 1) (U : Rot E) : ‖carryOp M U‖ ≤ 1 := by
  rw [carryOp,op_right,op_left];exact a

theorem carryOp_change (a : ‖M‖ ≤ 1) (U V : Rot E)
    (h : ‖op U-op V‖ ≤ ρ) : ‖carryOp M U - carryOp M V‖ ≤ 2*ρ := by
  have g : ‖op U⁻¹ - op V⁻¹‖ ≤ ρ := by
    change ‖op U.symm-op V.symm‖ ≤ ρ
    rw [← counit,← counit,← map_sub,adjoint.norm_map]
    exact h
  have e : carryOp M U-carryOp M V = (op U-op V)*M*op U⁻¹ +
      op V*(M*(op U⁻¹-op V⁻¹)) := by
    rw [carryOp,carryOp,sub_mul,sub_mul,← mul_assoc,mul_sub]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [op_right]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) a).trans h)
  rw [op_left]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans g)

omit [FiniteDimensional ℝ E] in
theorem carryOp_shift (M : E →L[ℝ] E) (V U : Rot E) :
    carryOp M (V*U) = op V * carryOp M U * op V⁻¹ := by
  simp only [carryOp,mul_inv_rev,map_mul,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem carryOp_mean (law : Law E) (M : E →L[ℝ] E) (V : Rot E) :
    law.mean (fun U => carryOp M (V*U)) =
      op V * law.mean (carryOp M) * op V⁻¹ := by
  simp only [Law.mean,carryOp_shift,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem carryOp_fix (a : ‖M‖ ≤ 1)
    (h : law.Compares A₁ ρ ε ε) (p : 0 ≤ ρ) (q : 0 ≤ ε) :
    Fixed A₁ id (law.mean (carryOp M)) (2*ε+(1+ε)*(2*ρ)+2*ε) := by
  intro V hv
  have b :
      ‖law.mean (fun U => carryOp M (V*U))-law.mean (carryOp M)‖ ≤
        2*ε+(1+ε)*(2*ρ)+2*ε := by
    refine opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    have u (U) : ‖carryOp M U z‖ ≤ 1 := (le_opNorm _ _).trans
      ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_bound a U))
    have g (U W : Rot E) (d : ‖op U - op W‖ ≤ ρ) :
        ‖carryOp M U z-carryOp M W z‖ ≤ 2*ρ := by
      rw [← sub_apply]
      exact (le_opNorm _ _).trans
        ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_change a U W d))
    simpa only [Law.mean,_root_.sum_apply,smul_apply,sub_apply] using
      h.vector q hv (f := fun U => carryOp M U z) u g (by positivity)
  rw [carryOp_mean,← op_right V,sub_mul,mul_assoc _ (op V⁻¹),← map_mul,inv_mul_cancel,
    map_one,mul_one,norm_sub_rev] at b
  exact b

end

/-! Conjugation by a ratio of two independent rotations with the same distribution. -/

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

def twirl (μ : Law E) (M : E →L[ℝ] E) :=
  μ.mean (carryOp (μ.mean fun V => carryOp M V⁻¹))

omit [FiniteDimensional ℝ E] in
theorem twirl_contract (μ : Law E) (u : ‖M‖ ≤ 1) : ‖twirl μ M‖ ≤ 1 :=
  mean_norm μ (carryOp_bound (mean_norm μ fun _ => carryOp_bound u _))

theorem twirl_fix (u : ‖M‖ ≤ 1)
    (big : 120000000 ≤ t)
    (h : μ.Compares A₁ (sideErr t) (sideErr t) (sideErr t)) :
    Fixed A₁ id (twirl μ M) (8*sideErr t) := by
  have e : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have z : ‖μ.mean (fun V => carryOp M V⁻¹)‖ ≤ 1 :=
    mean_norm μ fun _ => carryOp_bound u _
  exact fun _ hv => (carryOp_fix z h e e _ hv).trans (side_accuracy big)

omit [FiniteDimensional ℝ E] in
theorem twirl_expand (μ : Law E) (M : E →L[ℝ] E) :
    twirl μ M = μ.mean fun U => μ.mean fun V => carryOp M (U*V⁻¹) := by
  simp only [twirl,Law.mean,carryOp,mul_inv_rev,map_mul,mul_assoc,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

end

/-! Expressing matrix entries of a conjugate as sums of degree two tests. -/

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
theorem carry_entry (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (U : Rot E) :
    ⟪carryOp M U x,y⟫ =
      ∑ i, testProd ![e i,M (e i)] ![x,y] U := by
  change ⟪U (M (U.symm x)),y⟫ = _
  rw [← e.sum_repr' (U.symm x)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,testProd,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  refine sum_congr rfl fun i _ => ?_
  rw [← U.inner_map_map (e i) (U.symm x),U.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem carry_average (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (law : Law E) (f : Rot E → Rot E) :
    ⟪law.mean (fun U => carryOp M (f U)) x,y⟫ =
      ∑ i, law.mean (fun U => testProd ![e i,M (e i)] ![x,y] (f U)) := by
  simp only [Law.mean,_root_.sum_apply,smul_apply,sum_inner,real_inner_smul_left,
    carry_entry e,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]

end

/-! Second moment comparison implies commutation in operator norm. -/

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

theorem LeftMoments.degree_two (f : LeftMoments law Q J K k δ)
    (q : 2 ≤ k) (v : Admissible Q J K X) (u : ‖M‖ ≤ 1)
    (p : 0 ≤ δ) :
    commError (law.mean (carryOp M)) X ≤ dR E*δ := by
  let e := stdOrthonormalBasis ℝ E
  rw [commError_as_conjugate,← carryOp_mean]
  unfold dR
  refine opNorm_le_of_unit_norm (by positivity) fun x nx => norm_from_tests _ fun y ny => ?_
  rw [sub_apply,inner_sub_left,carry_average e M x y law (fun U => U),carry_average e M x y law (fun U => X*U),← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ E), δ := by
      apply sum_le_sum
      intro i _
      have h := (e.orthonormal.norm_eq_one i).le
      refine le_trans (le_abs_self _) (f X v (Ω:=Fin 2) (by simpa only [Fintype.card_fin] using q)
        ![e i,M (e i)] ![x,y] ?_ ?_)
      · intro j
        fin_cases j
        · exact h
        exact mesh_contract u h
      intro j
      fin_cases j
      · exact nx.le
      exact ny
    _ = _ := by simp

end

/-! Removing the auxiliary mean for an already almost invariant operator. -/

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
theorem mean_carry_close (w : LawWords law D n) (u : Fixed (D^n) id M ε) :
    ‖M-law.mean (carryOp M)‖ ≤ ε := by
  have e : M = ∑ i ∈ law.atoms, law.mass i • M := by
    rw [← sum_smul,law.total,one_smul]
  unfold Law.mean
  conv_lhs => arg 1;lhs;rw [e]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*ε := by
      refine sum_le_sum fun i hi => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (law.pos i hi)]
      have b : commError M i.2 ≤ ε := u _ (w i hi)
      rw [commError_as_conjugate] at b
      exact mul_le_mul_of_nonneg_left b (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem carry_perturb (v : commError N X ≤ a) (w : ‖M-N‖ ≤ b) :
    commError M X ≤ a+2*b := by
  have p : ‖(M-N)*op X-op X*(M-N)‖ ≤ 2*b := by
    refine (norm_sub_le _ _).trans ?_
    rw [op_right,op_left,two_mul]
    exact add_le_add w w
  unfold commError at *
  refine (norm_le_norm_add_norm_sub (N*op X-op X*N) (M*op X-op X*M)).trans (add_le_add v ?_)
  rw [norm_sub_rev]
  rw [sub_mul,mul_sub] at p
  convert p using 2
  abel

end

/-! Testing commutation against all field rotations fixing the exceptional space pointwise. -/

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

theorem FieldDesign.admissible_error (m : FieldDesign t p D T J K Q law η)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (u : ‖M‖ ≤ 1)
    (fix : Fixed (D^n) id M ε)
    (le : reachField η (tower t 26268770) ≤ n) (v : Admissible Q J K X) :
    commError M X ≤ dR E*(tower t 26258770)⁻¹+2*ε := by
  have w : LawWords law D n := fun _ h =>
    pow_subset_pow_right one le (m.atom one h)
  have q : 2 ≤ t^12992000 := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) _)
  exact carry_perturb (m.test.degree_two q v u (inv_pos.mpr (tower_pos _ _)).le)
    (mean_carry_close w fix)

end

/-! Selecting a scalar from a possibly nonunit vector, and bounding its error at one point. -/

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

end

/-! Field transitivity transports the one-point approximation to every good direction. -/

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

theorem restrict_op (p : 0 ≤ a) (u : ∀ x ∈ Q, ‖x‖ = 1 → ‖M x‖ ≤ a) :
    ‖M*Q.starProjection‖ ≤ a := by
  have z : ‖M.comp Q.subtypeL‖ ≤ a :=
    opNorm_le_of_unit_norm p fun x hx => u _ x.prop hx
  apply opNorm_le_of_unit_norm p
  intro x hx
  exact ((M.comp Q.subtypeL).le_opNorm ⟨Q.starProjection x,starProjection_apply_mem _ _⟩).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((Q.norm_starProjection_apply_le x).trans hx.le)).trans z)

theorem scalar_approx (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (u : ‖M‖ ≤ 1) (p : 0 ≤ a)
    (v : ∀ X, Admissible Q J K X → commError M X ≤ a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*Qᗮ.starProjection‖ ≤ 2*a := by
  obtain ⟨x,h,n⟩ := perp_unit (P:=Q) (by omega)
  let F := fieldLine J K x
  have fx : x ∈ F := (scalar_one J K).line x
  have sm := sign_distance fx n (v _ (field_sign s (field_free (Q:=Q) s (by rwa [f]))))
  obtain ⟨N,l,k,d⟩ := line_fit s (starProjection_apply_mem F (M x)) n
    ((F.norm_starProjection_apply_le _).trans (mesh_contract u n.le))
  refine ⟨N,l,d,restrict_op (by positivity) ?_⟩
  intro y g e
  obtain ⟨U,t,rfl⟩ := good_transitive s f dim h g (n.trans e.symm)
  have b : ‖M (U x)-U (M x)‖ ≤ a :=
    ((M*op U-op U*M).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans (v _ t))
  have j : N (U x) = U (N x) := DFunLike.congr_fun (l.comm t.left t.right) x
  rw [sub_apply,j,k,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (M x)) _).trans (add_le_add b ?_)
  rw [← map_sub,U.norm_map]
  exact sm

end

/-! Transferring scalar approximation through the averaged projection. -/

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

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem comm_shift (k : N*op X = op X*N) :
    commError (M-N) X = commError M X := by
  rw [commError,commError,sub_mul,mul_sub,k,sub_sub_sub_cancel_right]

theorem Shield.scalar (v : Shield (relatives s B) t n (reachField η (tower t 26268770)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1) (ep : 0 ≤ ε)
    (fix : Fixed ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26268770))) id M ε) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*P.starProjection‖ ≤
      2*(2*(dR E*(tower t 26258770)⁻¹+2*ε)+ε) := by
  have h := (pulse_ranks z.big z.high.le m.rank).1
  have k (X : Rot E) := m.admissible_error (X:=X) z.big (rel_one z.ne) u fix
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (height_pos _ _) r))
  have p : 0 ≤ dR E*(tower t 26258770)⁻¹+2*ε := by
    have := tower_pos t 26258770
    unfold dR
    positivity
  obtain ⟨N,l,g,a⟩ := scalar_approx z.units m.field (by omega) u p k
  refine ⟨N,l,g,v.transfer a ?_⟩
  intro X h
  rw [id_eq,comm_shift (l.comm (word_central z.left h) (word_central z.right h))]
  exact fix _ h

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
