/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTurnTiny

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A real diagonal formula for every power difference. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

theorem cos_diag_inner (h : Diagonal e (cosOp X) c₁) (i : ι) (n : ℕ) :
    ⟪op (X^n) (e i),e i⟫ = turnCos n (c₁ i) := by
  have w := congrArg (fun v => ⟪v,e i⟫) (cosOp_eval h n i)
  simp only [cosOp,← reverse_adj,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    adjoint_inner_left,real_inner_comm (e i) (op _ (e i)),real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one] at w
  rw [real_inner_comm]
  linarith only [w]

def lagIndex (n k : ℕ) := n-k+(k-n)

omit [FiniteDimensional ℝ E] in
theorem rotate_pair (X : Rot E) (x : E) (n k : ℕ) :
    ⟪op (X^n) x,op (X^k) x⟫ = ⟪op (X^(lagIndex n k)) x,x⟫ := by
  have aux (a b : ℕ) (p : b ≤ a) :
      ⟪op (X^a) x,op (X^b) x⟫ = ⟪op (X^(lagIndex a b)) x,x⟫ := by
    rw [show lagIndex a b = a-b by unfold lagIndex;omega,show X^a = X^b*X^(a-b) by
      rw [← pow_add,Nat.add_sub_of_le p]]
    exact (X^b).inner_map_map ((X^(a-b)) x) x
  rcases le_total k n with p|p
  · exact aux _ _ p
  rw [real_inner_comm,show lagIndex n k = lagIndex k n by unfold lagIndex;omega];exact aux _ _ p

theorem rotate_cosine (h : Diagonal e (cosOp X) c₁) (i : ι) (n k : ℕ) :
    ⟪op (X^n) (e i),op (X^k) (e i)⟫ = turnCos (lagIndex n k) (c₁ i) := by
  rw [rotate_pair,cos_diag_inner h]

end

/-! Double angle and positivity of the product kernel, over the reals. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

omit [FiniteDimensional ℝ E] in
theorem double_cos_op (X : Rot E) :
    cosOp (X^2) = (2:ℝ) • (cosOp X * cosOp X) - 1 := by
  simpa only [Nat.zero_add,pow_zero,cosOp_one,pow_one] using cosOp_rec X 0

omit [FiniteDimensional ℝ E] in
theorem cosine_double (h : Diagonal e (cosOp X) c₁) (i : ι) (n : ℕ) :
    turnCos (n*2) (c₁ i) = 2*turnCos n (c₁ i)^2 - 1 := by
  have a := cosOp_eval h (n*2) i
  rw [pow_mul,double_cos_op,sub_apply,smul_apply] at a
  change (2:ℝ) • cosOp (X^n) (cosOp (X^n) (e i)) - e i = _ at a
  rw [cosOp_eval h,map_smul,cosOp_eval h] at a
  have b := congrArg (fun v => ⟪v,e i⟫) a
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one] at b
  linarith only [b]

def cosKernel (l : ℕ) (a b : ℝ) :=
  ∑ n ∈ range l, ∑ k ∈ range l, turnCos (lagIndex n k) a*turnCos (lagIndex n k) b

theorem cos_kernel_pos (h : Diagonal e (cosOp X) c₁) (i j : ι) (l : ℕ) :
    0 ≤ cosKernel l (c₁ i) (c₁ j) := by
  let u (n : ℕ) := op (X^n) (e i) ⊗ₜ[ℝ] op (X^n) (e j)
  have r := sq_nonneg ‖∑ n ∈ range l, u n‖
  rw [← real_inner_self_eq_norm_sq] at r
  rw [sum_inner] at r
  simpa only [cosKernel,u,inner_sum,inner_tmul,rotate_cosine h] using r

end

/-! A lower bound on the cosine kernel for neighboring eigenvalues. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

theorem cos_kernel_diag (h : Diagonal e (cosOp X) c₁) (i : ι) (l : ℕ) :
    (l:ℝ)^2 / 2 ≤ cosKernel l (c₁ i) (c₁ i) := by
  have r := sq_nonneg ‖∑ n ∈ range l, op (X^(n*2)) (e i)‖
  rw [← real_inner_self_eq_norm_sq] at r
  have a (n k : ℕ) : lagIndex (n*2) (k*2) = lagIndex n k * 2 := by
    unfold lagIndex; omega
  rw [sum_inner] at r
  simp only [inner_sum,rotate_cosine h,a,cosine_double h,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,← mul_sum] at r
  unfold cosKernel
  simp only [← sq]
  linarith only [r]

theorem cosine_compare (a₀ : |a| ≤ 1) (b₀ : |b| ≤ 1) (p : k ≤ l)
    (sm : (l:ℝ)^2*|a-b| ≤ 1/4) :
    turnCos k a * turnCos k a - turnCos k a * turnCos k b ≤ 1/4 := by
  rw [← mul_sub,← turnSlope_eq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (turnCos_le _ a₀) (mul_le_mul_of_nonneg_left
    ((turnSlope_le k a₀ b₀).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr p) 2)) (abs_nonneg _)) (by positivity) zero_le_one).trans ?_
  rw [one_mul,mul_comm];exact sm

theorem cos_kernel_near (h : Diagonal e (cosOp X) c₁) (i j : ι)
    (sm : (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4) :
    (l:ℝ)^2/4 ≤ cosKernel l (c₁ i) (c₁ j) := by
  have a : cosKernel l (c₁ i) (c₁ i) - cosKernel l (c₁ i) (c₁ j) ≤
      ∑ _ ∈ range l, ∑ _ ∈ range l, (1:ℝ)/4 := by
    unfold cosKernel
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro n hn
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro k hk
    apply cosine_compare (cosOp_unit h _) (cosOp_unit h _) _ sm
    simp only [mem_range] at hn hk
    unfold lagIndex;omega
  simp only [sum_const,card_range,nsmul_eq_mul] at a
  linarith only [a,cos_kernel_diag h i l]

end

/-! Spectral weights of a projection in a real orthonormal basis. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

def cosWeight (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) (i : ι) :=
  ⟪P.starProjection (e i),e i⟫

theorem cos_weight_unit (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) (i : ι) :
    0 ≤ cosWeight e P i ∧ cosWeight e P i ≤ 1 := by
  have p : cosWeight e P i = ‖P.starProjection (e i)‖^2 := by
    rw [cosWeight,← real_inner_self_eq_norm_sq,
      inner_starProjection_left_eq_right P (e i) (P.starProjection (e i)),
      starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),real_inner_comm]
  rw [p]
  exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ((P.norm_starProjection_apply_le _).trans_eq
    (e.orthonormal.norm_eq_one _))⟩

theorem cos_weight_sum (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) :
    ∑ i, cosWeight e P i = realTr P.starProjection := (realTr_basis e _).symm

theorem cos_projected (P : Submodule ℝ E) (X : Rot E) :
    realTr (P.starProjection * op X) = realTr (P.starProjection * cosOp X) := by
  have a := realTr_adj (P.starProjection*op X)
  rw [transpose_mul,proj_adj,reverse_adj,realTr_comm] at a
  rw [cosOp,mul_smul_comm,mul_add,map_smul,map_add,a,smul_eq_mul]
  ring

theorem cos_weight_power (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E) (n : ℕ) :
    realTr (P.starProjection*op (X^n)) = ∑ i, cosWeight e P i * turnCos n (c₁ i) := by
  rw [cos_projected,realTr_basis e]
  apply sum_congr rfl
  intro i _
  change ⟪P.starProjection (cosOp (X^n) (e i)),e i⟫ = _
  rw [cosOp_eval h,map_smul,real_inner_smul_left,mul_comm,cosWeight]

end

/-! Bounding a sum over positive and negative lags by two copies of one interval. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem lag_part (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (s : Finset ℕ)
    (a : ∀ k ∈ s, lagIndex n k < l)
    (b : Set.InjOn (lagIndex n) (s:Set ℕ)) :
    ∑ k ∈ s, f (lagIndex n k) ≤ ∑ k ∈ range l, f k := by
  rw [← sum_image b]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k h
    obtain ⟨i,w,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (a _ w)
  · exact fun k _ _ => p k

theorem lag_both (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (a : n < l) :
    ∑ k ∈ range l, f (lagIndex n k) ≤ 2*∑ k ∈ range l, f k := by
  rw [← sum_filter_add_sum_filter_not _ (fun k => k < n),two_mul]
  apply add_le_add <;> apply lag_part f p
  all_goals
    simp only [Set.InjOn,mem_coe,mem_filter,mem_range,lagIndex]
    omega

theorem lag_total (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (l : ℕ) :
    ∑ n ∈ range l, ∑ k ∈ range l, f (lagIndex n k) ≤
      (l:ℝ)*(2*∑ k ∈ range l, f k) := by
  exact (sum_le_sum fun _ h => lag_both f p (mem_range.mp h)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

end

/-! The weighted cosine energy is controlled by the projected traces. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

theorem swap_double (l : ℕ) (f : ι → ι → ℕ → ℕ → ℝ) :
    (∑ i, ∑ j, ∑ n ∈ range l, ∑ k ∈ range l, f i j n k) =
      ∑ n ∈ range l, ∑ k ∈ range l, ∑ i, ∑ j, f i j n k := by
  let A := (univ : Finset ι) ×ˢ (univ : Finset ι)
  let B := range l ×ˢ range l
  have a := sum_comm (s:=A) (t:=B) (f:=fun i n => f i.1 i.2 n.1 n.2)
  simpa only [A,B,sum_product] using a

theorem cos_energy (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E) (l : ℕ) :
    ∑ i, ∑ j, cosWeight e P i * cosWeight e P j * cosKernel l (c₁ i) (c₁ j) ≤
      (l:ℝ)*(2*∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2) := by
  refine le_trans ?_ (lag_total (fun k => realTr (P.starProjection * op (X^k))^2)
    (fun _ => sq_nonneg _) l)
  simp only [cosKernel,mul_sum]
  rw [swap_double]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro k _
  rw [cos_weight_power h,sq,sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end

/-! Partition a finite real spectrum at all its wide gaps. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

def upperCuts (v : ι → ℝ) (ρ x : ℝ) :=
  {y : ℝ | x ≤ y ∧ ∀ i, v i ≤ y ∨ y+ρ ≤ v i}

theorem cut_close {x₁ x₂ : ℝ} (v : ι → ℝ) (ρ : ℝ)
    (h : upperCuts v ρ x₁ = upperCuts v ρ x₂)
    (p : 0 ≤ ρ) : x₂ ≤ x₁+((Fintype.card ι:ℝ)+1)*ρ := by
  by_contra! ne
  have ex (i : Fin (Fintype.card ι+1)) :
      ∃ k, x₁+(i.val:ℝ)*ρ < v k ∧ v k < x₁+(i.val:ℝ)*ρ+ρ := by
    by_contra! r
    have w : x₁+(i.val:ℝ)*ρ ∈ upperCuts v ρ x₁ := by
      refine ⟨le_add_of_nonneg_right (by positivity),fun j => ?_⟩
      exact or_iff_not_imp_left.mpr fun l => r j (lt_of_not_ge l)
    rw [h] at w
    have d : (i.val:ℝ) ≤ (Fintype.card ι:ℝ)+1 := by exact_mod_cast i.isLt.le
    linarith only [w.1,ne,mul_le_mul_of_nonneg_right d p]
  choose f a b using ex
  have strict : StrictMono (fun i => v (f i)) := by
    intro i j ij
    have k : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
    change v (f i) < v (f j)
    linarith only [b i,a j,mul_le_mul_of_nonneg_right k p]
  have g := Fintype.card_le_of_injective f
    (fun i j z => strict.injective (congrArg v z))
  rw [Fintype.card_fin] at g
  omega

def specCode (v : ι → ℝ) (ρ : ℝ) (i : ι) := upperCuts v ρ (v i)

theorem spec_near {i j : ι} (h : specCode c₁ ρ i = specCode c₁ ρ j) (p : 0 ≤ ρ) :
    |c₁ i-c₁ j| ≤ ((Fintype.card ι:ℝ)+1)*ρ := by
  rw [abs_le]
  constructor <;> linarith only [cut_close c₁ ρ h p,cut_close c₁ ρ h.symm p]

omit [Fintype ι] in
theorem spec_apart {i j : ι} (h : specCode c₁ ρ i ≠ specCode c₁ ρ j) :
    ρ ≤ |c₁ i-c₁ j| := by
  by_contra! p
  rw [abs_lt] at p
  refine h (Set.ext fun x => ⟨fun a => ⟨?_,a.2⟩,fun a => ⟨?_,a.2⟩⟩)
  · rcases a.2 j with b|b
    · exact b
    linarith only [p.1,a.1,b]
  · rcases a.2 i with b|b
    · exact b
    linarith only [p.2,a.1,b]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
