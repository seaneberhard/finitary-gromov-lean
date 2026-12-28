/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhWindowPair

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A gap above one quarter for the mean of projections. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem slice_gap {ι : Type} [Fintype ι] {val₀ : ι → ℝ}
    (gp : 0 < δ) (fit : (Fintype.card ι:ℝ)*δ ≤ 1/4)
    (nn : ∀ i, 0 ≤ val₀ i) (tr : ∑ i, val₀ i ≤ (m:ℝ)) :
    ∃ s : Finset ι, s.card ≤ 4*m ∧ Separated s val₀ δ ∧ ∀ i ∉ s, |val₀ i| ≤ 1/2 := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => val₀ i-1/4) gp
  let s : Finset ι := {i | 1/4+x < val₀ i}
  have low (i) (p : i ∉ s) : val₀ i ≤ 1/4+x :=
    le_of_not_gt (fun e => p (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (h : i ∈ s) : 1/4+x+δ ≤ val₀ i := by
    have a := (mem_filter.mp h).2
    rcases gap i with y|y <;> linarith
  refine ⟨s,?_,?_,?_⟩
  · have u : (s.card:ℝ)*(1/4) ≤ m := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun i a => by linarith only [high i a,xp,gp])).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => nn i)).trans tr)
    exact_mod_cast (show (s.card:ℝ) ≤ 4*m by linarith only [u])
  · intro i hi j hj
    exact le_trans (by linarith only [high i hi,low j hj] : δ ≤ val₀ i-val₀ j) (le_abs_self _)
  intro i hi
  rw [abs_of_nonneg (nn i)]
  linarith only [low _ hi,bound,fit]

end

/-! Exact commutation and spectral control on the complement of the selected upper space. -/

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
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem axis_orthogonal_op (P : Submodule ℝ E) :
    Pᗮ.starProjection = 1-P.starProjection := by
  ext x
  exact starProjection_orthogonal_val x

theorem upper_comm (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (c : M*N=N*M) :
    (axis e₀ s₀)ᗮ.starProjection * N = N * (axis e₀ s₀)ᗮ.starProjection := by
  have v := h.cut (X:=N) (e:=0) sep p (by rw [c,sub_self,norm_zero])
  have g : (axis e₀ s₀).starProjection*N=N*(axis e₀ s₀).starProjection := by
    rw [mul_zero,mul_zero] at v
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm v (norm_nonneg _)))
  rw [axis_orthogonal_op,sub_mul,mul_sub,one_mul,mul_one,g]

theorem lower_cut (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (l : ∀ i ∉ s₀, |val₀ i| ≤ 1/2) :
    ‖M*(axis e₀ s₀)ᗮ.starProjection‖ ≤ 1/2 := by
  have a := h.residual s₀ 0 (by norm_num : (0:ℝ) ≤ 1/2) (by simpa using l)
  rw [zero_smul,sub_zero,upper_comm h sep p rfl] at a
  exact a

theorem fixed_orthogonal (h : Fixed D id P.starProjection ε) :
    Fixed D id Pᗮ.starProjection ε := by
  intro U u
  rw [commError,axis_orthogonal_op,sub_mul,mul_sub,mul_one,one_mul,sub_sub_sub_cancel_left,
    norm_sub_rev]
  exact h _ u

end

/-! A large projection on which the averaged exceptional projection has norm at most one half. -/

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
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

structure Screen (Q P : Submodule ℝ E) (μ : Law E) : Prop where
  rk : finrank ℝ Pᗮ ≤ 4*finrank ℝ Q
  reduce : ∀ N, μ.mean (tilted Q)*N = N*μ.mean (tilted Q) →
    P.starProjection*N = N*P.starProjection
  small : ‖μ.mean (tilted Q)*P.starProjection‖ ≤ 1/2

theorem screen_exists (μ : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Fixed D id (μ.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a) :
    ∃ P, Screen Q P μ ∧ Fixed D id P.starProjection a := by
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
    fixed_orthogonal ?_⟩
  · rw [orthogonal_orthogonal,axis_rank]
    exact s
  intro X x
  have w := h.cut (X:=op X) c gp (fix _ x)
  rw [Fintype.card_fin] at w
  exact w.trans room

end

/-! An estimate on the good columns of every conjugate transfers to the selected projection. -/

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
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem Screen.absorb (s : Screen Q P μ) (h : ‖M*(1-μ.mean (tilted Q))‖ ≤ ε) :
    ‖M*P.starProjection‖ ≤ 2*ε := by
  let Z := μ.mean (tilted Q)
  let R := P.starProjection
  have c : R*Z = Z*R := s.reduce _ rfl
  have p : R*R=R := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  have r : ‖R‖ ≤ 1 := by simpa [R,tilted] using tilted_bound P 1
  have b := (norm_mul_le (M*R) (Z*R)).trans
    (mul_le_mul_of_nonneg_left s.small (norm_nonneg _))
  rw [← mul_assoc, mul_assoc M R, c, mul_assoc M, mul_assoc Z,p] at b
  have a : ‖M*(1-Z)*R‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) r).trans h)
  have e : M*R=M*(1-Z)*R+M*(Z*R) := by
    rw [mul_sub,mul_one,sub_mul,mul_assoc M Z,sub_add_cancel]
  have n : ‖M*R‖ ≤ ‖M*(1-Z)*R‖+‖M*(Z*R)‖ := (congrArg norm e).le.trans (norm_add_le _ _)
  change ‖M*R‖ ≤ 2*ε
  linarith only [a,b,n]

end

/-! A transfer estimate for operators that almost commute with the averaging support. -/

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
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem screen_column (x : ‖M*Qᗮ.starProjection‖ ≤ a) (y : commError M X ≤ b) :
    ‖M*tilted Qᗮ X‖ ≤ a+b := by
  have p : ‖Qᗮ.starProjection‖ ≤ 1 := by simpa [tilted] using tilted_bound Qᗮ 1
  have g := (norm_mul_le (M*op X-op X*M) Qᗮ.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) p).trans y)
  rw [sub_mul,mul_assoc (op X)] at g
  rw [tilted,← mul_assoc,← mul_assoc,op_right]
  refine (norm_le_norm_add_norm_sub (op X*(M*Qᗮ.starProjection))
    (M*op X*Qᗮ.starProjection)).trans ?_
  rw [op_left]
  rw [norm_sub_rev]
  exact add_le_add x g

theorem Screen.transfer (s : Screen Q P μ) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : ∀ i ∈ μ.atoms, commError M i.2 ≤ b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  have e : 1-μ.mean (tilted Q)=μ.mean (tilted Qᗮ) := by
    rw [sub_eq_iff_eq_add',Law.mean,Law.mean,← sum_add_distrib]
    simp only [← smul_add,split_tilt,← sum_smul,μ.total,one_smul]
  refine s.absorb ?_
  rw [e,Law.mean,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ μ.atoms, μ.mass i*(a+b) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (μ.pos i hi)]
      exact mul_le_mul_of_nonneg_left (screen_column x (y i hi)) (μ.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,μ.total,one_mul]

end

/-! A common precision for two levels of averaging within the slow interval. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def sideSteps (t d : ℕ) :=
  heightN t 40000*(t^27187999*d^2+0+1)

theorem side_steps (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    sideSteps t d ≤ heightN t 60000 := by
  have h : 6000001 ≤ t := by omega
  have c : t^27187999*d^2+0+1 ≤ heightN t 40000 := by
    rw [← Nat.cast_le (α:=ℝ),height_cast]
    obtain ⟨p,m,_⟩ := pair_room big
    have one : 2 ≤ pairScale t := by linarith
    have a := (show (d:ℝ) ≤ power t 71300000 from Nat.cast_le.mpr dim).trans m
    have c := ((power_mono h (by decide : 27187999 ≤ (71300000:ℕ)))).trans m
    have q : 1 ≤ pairScale t := by linarith
    rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
    calc
      _ ≤ pairScale t*(pairScale t)^2+1 :=
        add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
          (zero_le_one.trans q)) le_rfl
      _ ≤ pairScale t ^ 4 := by
        rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
        linarith only [one_le_pow₀ q (n:=3),
          mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
      _ ≤ _ := tower_raise h (by decide) (by omega)
  refine (Nat.mul_le_mul_left (heightN t 40000) c).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem side_length (big : 120000000 ≤ t) (dim : d ≤ t^71300000)
    (k n q : ℕ) (min : 60000 ≤ k) (next : k < j) :
    heightN t k*n*q * sideSteps t d ≤ heightN t j*n*q := by
  rw [show heightN t k*n*q*sideSteps t d=heightN t k*sideSteps t d*n*q by ring]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul_left _ ((side_steps big dim).trans (height_le big min))).trans ?_
  rw [← sq]
  exact height_raise big next (by omega)

end

/-! A short averaging law at any of the intermediate lengths. -/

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

def sideErr (t : ℕ) := (tower t 40000)⁻¹

theorem side_law (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (one : 1 ∈ D) (n q : ℕ) (lo : 60000 ≤ k) (hi : k < j) :
    ∃ μ, LawWords μ D (heightN t j*n*q) ∧
      μ.Compares (D^(heightN t k*n*q)) (sideErr t) (sideErr t) (sideErr t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 40000
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t 27187998)⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by decide))
  have b : 1 ≤ (heightN t 40000:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=sideSteps t (finrank ℝ E)) (a:=0)
    (D^(heightN t k*n*q)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,m⟩
  intro r hr
  obtain ⟨a,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ a).trans (side_length big dim k n q lo hi)) v

end

/-! Spending the precision of the first average on a spectral gap. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem side_accuracy (big : 120000000 ≤ t) :
    2*sideErr t+(1+sideErr t)*(2*sideErr t)+2*sideErr t ≤ 8*sideErr t := by
  have a : sideErr t ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
  have b : 0 ≤ sideErr t := inv_nonneg.mpr (tower_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right a b]

theorem side_price (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(8*sideErr t)) ≤ (tower t 10000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big dim (by decide : 3 < 20000)
    (by norm_num : (8:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(8*sideErr t))=
    (8*(d:ℝ)^2)*(tower t 20000*sideErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 10000 ≤ 20000))
  unfold sideErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  exact (mul_le_mul_of_nonneg_right k (inv_pos.mpr (tower_pos t 40000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

end

/-! The trace deficit of the selected projection is negligible relative to dimension. -/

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
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem Screen.rank (v : Screen Q P μ)
    (big : 120000000 ≤ t) (low : t^70479000 < finrank ℝ E)
    (rk : finrank ℝ Q ≤ t^70405000) :
    finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E := by
  have tp : 0 < t := by omega
  refine (Nat.mul_le_mul_right _ (v.rk.trans (Nat.mul_le_mul (by omega : 4 ≤ t) rk))).trans ?_
  rw [← pow_succ',← pow_add]
  exact (Nat.pow_le_pow_right tp (by decide)).trans low.le

theorem screen_trace (v : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) :
    (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E := by
  have h : realTr Pᗮ.starProjection ≤ dR Pᗮ := by
    simpa only [dR,tilted,inv_one,map_one,one_mul,mul_one] using trace_tilt Pᗮ 1
  rw [axis_orthogonal_op,map_sub,realTr_one] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^70000)).trans ?_
  unfold dR
  exact_mod_cast v

end

/-! Choosing a large subspace for the projected energy increment. -/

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

structure Shield (D : Finset (Rot E)) (t n q : ℕ) (Q P : Submodule ℝ E) : Prop where
  rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E
  fix : Fixed (D^(heightN t 70000*n*q)) id P.starProjection (tower t 10000)⁻¹
  lift : ∃ μ, Screen Q P μ ∧ LawWords μ D (heightN t 80000*n*q)

theorem FieldDesign.shield (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (n q : ℕ) :
    ∃ P, Shield (relatives s B) t n q Q P := by
  obtain ⟨μ,supp,u⟩ := side_law z.big z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 70000) (by decide : 70000 < 80000)
  have ep : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have fix := tilted_fix Q u ep ep
  obtain ⟨fit,room⟩ := side_price z.big z.dim
  obtain ⟨P,w,f⟩ := screen_exists μ Q (inv_pos.mpr (tower_pos t 20000)) fit
    (ε:=8*sideErr t) (D:=(relatives s B)^(heightN t 70000*n*q))
    (fun _ h => (fix _ h).trans (side_accuracy z.big)) room
  exact ⟨P,w.rank z.big z.high m.rank,f,μ,w,supp⟩

theorem Shield.trace (v : Shield D t n q Q P) :
    (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E :=
  screen_trace v.rk

theorem Shield.transfer (v : Shield D t n q Q P) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : Fixed (D^(heightN t 80000*n*q)) id M b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  obtain ⟨μ,scr,supp⟩ := v.lift
  exact scr.transfer x fun _ hi => y _ (supp _ hi)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
