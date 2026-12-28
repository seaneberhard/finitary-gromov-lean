/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhNormalInitial

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A finite-dimensional correlation bound by diagonal dominance. -/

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

theorem gram_collision (v : Fin n → E) (h : finrank ℝ E < n)
    (p : 0 ≤ a) (r : ∀ i, ‖v i‖^2 = b)
    (q : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a) : b ≤ (n:ℝ)*a := by
  have z : ¬LinearIndependent ℝ v := by
    intro c
    exact h.not_ge ((Fintype.card_fin _).symm.le.trans c.fintype_card_le_finrank)
  rw [Fintype.linearIndependent_iff] at z
  push Not at z
  obtain ⟨g,d,i,e⟩ := z
  obtain ⟨j,_,m⟩ := exists_max_image univ (fun k => |g k|) ⟨i,mem_univ _⟩
  have vj := (abs_pos.mpr e).trans_le (m i (mem_univ _))
  have s : ∑ k, g k*⟪v k,v j⟫ = 0 := by
    simp only [← real_inner_smul_left,← sum_inner,d,inner_zero_left]
  have l : |∑ k ∈ univ.erase j, g k*⟪v k,v j⟫| ≤
      ∑ _k : Fin n, |g j| * a := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (erase_subset j univ) fun _ _ _ => by positivity))
    apply sum_le_sum
    intro k hk
    rw [abs_mul]
    exact mul_le_mul (m k (mem_univ _)) (q k j (mem_erase.mp hk).1) (abs_nonneg _) vj.le
  rw [sum_erase_eq_sub (mem_univ _),s,zero_sub,abs_neg,abs_mul,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg ‖v j‖),r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm] at l
  exact le_of_mul_le_mul_left l vj

end

/-! A short positive power has substantial trace correlation with a given matrix. -/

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

theorem orbit_inner (X : Rot E) (M : E →L[ℝ] E) (p : n ≤ k) :
    ⟪vec (op (X^n)*M),vec (op (X^k)*M)⟫ =
      realTr (adjoint M * (op (X^(k-n))*M)) := by
  rw [vec_trace,transpose_mul,reverse_adj,mul_assoc,← mul_assoc (op (X^n)⁻¹),
    ← map_mul,show (X^n)⁻¹*X^k = X^(k-n) by
      rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le p]]

theorem orbit_collision (X : Rot E) (M : E →L[ℝ] E) (p : 0 ≤ a)
    (h : ∀ j : ℕ, 0 < j → j ≤ (finrank ℝ E)^2 →
      |realTr (adjoint M * (op (X^j)*M))| ≤ a) :
    ‖M‖^2 ≤ ((dR E)^2+1)*a := by
  let N := (finrank ℝ E)^2+1
  let v (i : Fin N) := vec (op (X^i.val)*M)
  have e (i j : Fin N) (p : i < j) : |⟪v i,v j⟫| ≤ a := by
    unfold v
    rw [orbit_inner X M p.le]
    exact h _ (by omega) (by unfold N at *;omega)
  have r (i j : Fin N) (p : i ≠ j) : |⟪v i,v j⟫| ≤ a := by
    rcases lt_or_gt_of_ne p with l|l
    · exact e i j l
    have h' : ⟪v i,v j⟫ = ⟪v j,v i⟫ := real_inner_comm (v j) (v i)
    exact (congrArg abs h').le.trans (e j i l)
  have g : finrank ℝ (E ⊗[ℝ] E) < N := by
    rw [finrank_tensorProduct,← sq];exact Nat.lt_succ_self _
  have f := gram_collision v g p (b:=‖vec M‖^2)
    (fun i => by unfold v;rw [hs_left_op]) r
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_vec _) _).trans (f.trans_eq
    (by simp only [N,dR,Nat.cast_add,Nat.cast_pow,Nat.cast_one]))

end

/-! Linearize the change of a positive power under conjugation. -/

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

def conjugateDiff (X Y : Rot E) := op (Y⁻¹*X*Y)-op X

def turnResidual (X Y : Rot E) (M : E →L[ℝ] E) (j : ℕ) :=
  conjugateDiff (X^j) Y - (j:ℝ) • (op (X^j)*M)

omit [FiniteDimensional ℝ E]

theorem diff_turn (X Y : Rot E) :
    conjugateDiff X Y = op X * offset (turnComm X Y) := by
  rw [conjugateDiff,turnComm,offset,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]

theorem residual_step (X Y : Rot E) (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    turnResidual X Y M (j+1) =
      turnResidual X Y M j * op (Y⁻¹*X*Y) +
      (j:ℝ) • (op (X^j)*(M*op (Y⁻¹*X*Y)-op X*M)) := by
  have e : op (Y⁻¹*X*Y) = op X*M+op X := sub_eq_iff_eq_add.mp h
  have l : Y⁻¹*X^(j+1)*Y = Y⁻¹*X^j*Y*(Y⁻¹*X*Y) := by
    rw [pow_succ];simp only [mul_assoc,mul_inv_cancel_left]
  unfold turnResidual conjugateDiff
  rw [l,pow_succ,map_mul _ (Y⁻¹*X^j*Y),map_mul _ (X^j),Nat.cast_add,Nat.cast_one,
    add_smul,one_smul,sub_mul,sub_mul,smul_mul_assoc,mul_sub,smul_sub]
  simp only [mul_assoc (op (X^j))]
  rw [show op (X^j) * op (Y⁻¹*X*Y) = op (X^j) * (op X*M)+op (X^j)*op X by rw [e,mul_add]]
  abel

theorem residual_single (h : conjugateDiff X Y = op X*M) :
    ‖M*op (Y⁻¹*X*Y)-op X*M‖ ≤ commError M X + ‖M‖^2 := by
  have e : op (Y⁻¹*X*Y) = op X*M+op X := sub_eq_iff_eq_add.mp h
  rw [e,mul_add,add_sub_assoc,add_comm (commError M X),sq]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_mul_le _ _).trans_eq (by rw [op_left])

end

/-! The quadratic error and a cyclic trace estimate for powers. -/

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

omit [FiniteDimensional ℝ E] in
theorem turn_residual_norm (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    ‖turnResidual X Y M j‖ ≤ (j:ℝ)^2 * (commError M X + ‖M‖^2) := by
  induction j with
  | zero => simp [turnResidual,conjugateDiff]
  | succ j ih =>
    rw [residual_step _ _ h]
    refine (norm_add_le _ _).trans ?_
    rw [op_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),op_left,
      Nat.cast_add,Nat.cast_one]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (residual_single h)
      (Nat.cast_nonneg j))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])
      (add_nonneg (commError_nonneg _ _) (sq_nonneg _))

theorem diff_trace (X Y : Rot E) (M : E →L[ℝ] E) :
    |realTr (adjoint M * conjugateDiff X Y)| ≤ dR E * commError M Y := by
  rw [diff_turn,← commError_adjoint]
  refine abs_le.mpr ⟨?_,comm_pairing X Y _⟩
  have c := comm_pairing X Y (-adjoint M)
  rw [neg_mul,map_neg,commError_neg] at c
  exact neg_le.mp c

theorem residual_trace (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    |realTr (adjoint M * turnResidual X Y M j)| ≤
      dR E * (‖M‖ * ((j:ℝ)^2 * (commError M X + ‖M‖^2))) := by
  refine (realTr_bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans ?_) (dR_nonneg _))
  rw [adjoint.norm_map]
  exact mul_le_mul_of_nonneg_left (turn_residual_norm h _) (norm_nonneg _)

end

/-! An upper bound on all the positive-power correlations up to the dimension squared. -/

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

theorem turn_correlation (h : conjugateDiff X Y = op X*M) (lo : 0 < j)
    (hi : j ≤ (finrank ℝ E)^2) (x : commError M X ≤ ε) (y : commError M Y ≤ ε) :
    |realTr (adjoint M * (op (X^j)*M))| ≤
      dR E*ε + dR E*‖M‖*(dR E)^2*(ε+‖M‖^2) := by
  have d := dR_nonneg E
  have jp : 1 ≤ (j:ℝ) := by exact_mod_cast lo
  have l : (j:ℝ) ≤ (dR E)^2 := by unfold dR;exact_mod_cast hi
  have g := residual_trace h j
  rw [turnResidual,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul] at g
  have a := diff_trace (X^j) Y M
  have c := (abs_le.mp g)
  have e := abs_le.mp (a.trans (mul_le_mul_of_nonneg_left y d))
  have r := mul_le_mul_of_nonneg_left
    (mul_le_mul l (add_le_add_left x (‖M‖^2)) (add_nonneg (commError_nonneg _ _) (sq_nonneg _))
      (sq_nonneg _)) (mul_nonneg d (norm_nonneg M))
  have w := mul_le_mul_of_nonneg_right (show 0 ≤ (j:ℝ) - 1 by linarith only [jp])
    (mul_nonneg d ((commError_nonneg _ _).trans y))
  have z := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg j)
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by positivity)
  rw [show (j:ℝ) * |realTr (adjoint M * (op (X^j)*M))| =
      |(j:ℝ)*realTr (adjoint M * (op (X^j)*M))| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]]
  exact abs_le.mpr ⟨by linarith only [z,w,c.2,e.1],by linarith only [z,w,c.1,e.2]⟩

theorem turn_collision (h : conjugateDiff X Y = op X*M)
    (x : commError M X ≤ ε) (y : commError M Y ≤ ε) :
    ‖M‖^2 ≤ (dR E^2+1)*(dR E*ε + dR E*‖M‖*dR E^2*(ε+‖M‖^2)) := by
  have d := dR_nonneg E
  have r := (commError_nonneg _ _).trans y
  exact orbit_collision X M (by positivity) (fun _ l u => turn_correlation h l u x y)

end

/-! Absorb the cubic remainder at polynomial resolution. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem turn_absorb (x : 1 ≤ a) (y : 0 ≤ b) (u : 0 ≤ ε)
    (h : 4*a^5*b ≤ 1)
    (z : b^2 ≤ (a^2+1)*(a*ε + a*b*a^2*(ε+b^2))) :
    b^2 ≤ 8*a^5*ε := by
  have l : 1 ≤ a^2 := one_le_pow₀ x
  have p := mul_le_mul_of_nonneg_right (show a^2+1 ≤ 2*a^2 by linarith)
    (show 0 ≤ a*ε + a*b*a^2*(ε+b^2) by positivity)
  have q := mul_le_mul_of_nonneg_right h (show 0 ≤ ε+b^2 by positivity)
  have r := mul_le_mul_of_nonneg_right
    (show a^3 ≤ a^5 from pow_le_pow_right₀ x (by decide)) u
  have s := mul_le_mul_of_nonneg_right (show 1 ≤ a^5 from one_le_pow₀ x) u
  linarith only [z,p,q,r,s,u]

end

/-! An inverse-polynomial commutator of normal words is exponentially small. -/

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

theorem FieldDesign.turn_tiny (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26232603) X)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26232603) Y)
    (h : 4 * dR E^5 * commError (op X) Y ≤ 1)
    (s₁ : commError (op X) Y ≤ 1/10^10) :
    commError (op X) Y ≤ (tower t 26235937)⁻¹ := by
  have a := height_factor z.big (le_refl (heightN t 26232603)) (by decide)
    (by decide : 26232603 < 26233270) (by decide : 4 ≤ 80000)
  have b := height_le z.big (by decide : 26232603 ≤ 26233937)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have f := pow_subset_pow_right o
    (window_mono z.big (by decide : 26234603 ≤ 26237270) η)
  have g : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26233270) (turnComm X Y) :=
    (((u.inv.mul v.inv).mul u).mul v).weaken (by omega) (Subset.refl _)
  obtain ⟨j,l,n⟩ := g
  have e := (m.normalized_gap z n l (by
    refine (vec_bound _).trans ?_
    rw [turn_norm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
      (commError_nonneg _ _) s₁ 2).trans (by norm_num)) (Nat.cast_nonneg _))).2
  obtain ⟨_,i,k⟩ := u.weaken b f
  obtain ⟨_,r,y⟩ := v.weaken b f
  have c := turn_collision (ε:=(tower t 26236603)⁻¹) (diff_turn X Y) (by rw [error_offset];exact e _ i _ k)
    (by rw [error_offset];exact e _ r _ y)
  rw [turn_norm] at c
  have d : 1 ≤ dR E := by
    unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by have := z.high;omega)
  have w := turn_absorb d (commError_nonneg _ _)
    (inv_nonneg.mpr (tower_pos _ _).le) h c
  have a₁ := dim_fee z.big z.dim (by decide : 3 < 26235937)
    (by norm_num : (8:ℝ) ≤ 80000) (by have := z.big;omega : 5+1 ≤ t)
  have a₂ := inv_gap z.big (by decide : 26235937 < 26236603) a₁
    (by have := z.big;omega : 2+1 ≤ t)
  exact le_of_sq_le_sq (w.trans a₂) (inv_nonneg.mpr (tower_pos _ _).le)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
