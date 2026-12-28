/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhHarmonic

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A single projected column can be fixed to high precision by a small restriction of the labels. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open ContinuousLinearMap TensorProduct InnerProductSpace
variable [Finite I] [FiniteDimensional ℝ F] [DecidableEq (Rot E)]
  {b : ℕ} {V₀ : Submodule ℝ F} {ε : ℝ}

theorem shrink_record (R : Rot E → Rot F)
    (near : Fixed (relatives s B) R V₀.starProjection δ)
    (d : 0 ≤ δ) (ne : s.Nonempty) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ V₀ ≤ b) {y : F} (hy : y ∈ V₀) (norm : ‖y‖ ≤ 1) :
    ∃ z ∈ s, ∃ v, Shrink s v (2^b) ∧ ∀ i ∈ v, ∀ j ∈ v,
      ‖R ((B z)⁻¹*B i) y-R ((B z)⁻¹*B j) y‖ ≤ ε := by
  obtain ⟨z,hz⟩ := ne
  have f : Fixed s (fun i => R ((B z)⁻¹*B i)) V₀.starProjection δ :=
    fun _ h => near _ (rel_pair hz h)
  obtain ⟨g,c,h⟩ := record_one f d fit room ⟨y,hy⟩ norm
  obtain ⟨v,sub,_,p,same⟩ := select_color g s (fun i => op (B i)) (-1) ⟨z,hz⟩
  refine ⟨z,hz,v,labels_keep ⟨z,hz⟩ sub (B:=B) (p.trans (Nat.mul_le_mul_right _ c)),?_⟩
  exact fun i hi j hj => h i (sub hi) j (sub hj) (same _ hi _ hj)

variable [FiniteDimensional ℝ E] {H : Submodule ℝ (E ⊗[ℝ] E)}

omit [FiniteDimensional ℝ F] in
theorem fix_matrix (near : Fixed (relatives s B) (fun U => congrIsometry U U) H.starProjection δ)
    (d : 0 ≤ δ) (ne : s.Nonempty) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ H ≤ b) {Y : E ⊗[ℝ] E} (hy : Y ∈ H) (norm : ‖Y‖ ≤ 1) :
    ∃ v, Shrink s v (2^b) ∧ Fixed (relatives v B) id (mat Y) ε := by
  obtain ⟨z,_,v,c,h⟩ := shrink_record _ near d ne fit room hy norm
  refine ⟨v,c,?_⟩
  intro X hx
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack hx
  rw [id_eq,← act_rebase (B z),← mat_act,← mat_act,← map_sub]
  exact (mat_op _).trans (h i hi j hj)

end

/-! Every unit vector of a small supported harmonic pair space has a short rank approximation. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable [Finite I] {L₀ : Submodule ℝ (E ⊗[ℝ] E)}

omit [Finite I] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem matrix_fee (a : 120000000 ≤ t) (size : n ≤ t^44354700) :
    (t^27187998+3)*n ≤ t^71542700 := by
  have tp : 0 < t := by omega
  have c := pow_pos tp 27187998
  have h : t^27187998+3 ≤ t^27187999 := by
    rw [pow_succ' _ 27187998]
    have l := Nat.mul_le_mul_right (t^27187998) (by omega : 4 ≤ t)
    omega
  rw [show 71542700 = 27187999 + 44354700 + 1 by decide, pow_succ]
  exact ((Nat.mul_le_mul h size).trans (pow_add _ _ _).symm.le).trans
    (Nat.le_mul_of_pos_right _ tp)

theorem Selected.matrix_space (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^44354700)
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (x : E ⊗[ℝ] E) (hx : x ∈ L₀) (n : ‖x‖ ≤ 1)
    (harm : PairHarmonic J K x) (supp : Pᗮ.starProjection * mat x = mat x) :
    ApproxRank (mat x) (t^44355000) (9*(power t 11700000)⁻¹) := by
  have h := z.room.2.1
  have a := (rank_range (k:=k) z.big h.le d.step.le).1
  have b := le_mul_of_one_le_right h.le (one_le_pow₀ (tower_one t 26268770) (n:=k))
  have r := b.trans a
  have g := mul_le_mul_of_nonneg_right (z.test_room.1) (h.le.trans r)
  have chance : ((2:ℝ)^(t^27187998))⁻¹+2*σ ≤ testScale t*rankTime t k η i := by
    have l := z.low
    unfold tower at l
    linarith only [l, r, h, g, fee]
  obtain ⟨v,sub,m⟩ := fix_matrix near sp d.sub.2.1 chance (matrix_fee z.big small) hx n
  exact d.harmonic z le_rfl stop sub (by rwa [vec_mat]) m (by rwa [vec_mat]) supp

end

/-! Finite matrix moments. The crossed term is charged to the right Gram matrix. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def lg (W : E →L[ℝ] E) := W * adjoint W

def rg (W : E →L[ℝ] E) := adjoint W * W

theorem lg_adjoint (W : E →L[ℝ] E) : adjoint (lg W) = lg W := by
  rw [lg,transpose_mul,adjoint_adjoint]

theorem rg_adjoint (W : E →L[ℝ] E) : adjoint (rg W) = rg W := by
  rw [rg,transpose_mul,adjoint_adjoint]

theorem crossed (W Z : E →L[ℝ] E) :
    ‖vec (W*adjoint Z)‖^2 = ⟪vec (rg W),vec (rg Z)⟫ := by
  rw [vec_square,vec_trace,rg_adjoint,transpose_mul,adjoint_adjoint,rg,rg,
    mul_assoc,← mul_assoc (adjoint W),realTr_comm Z, mul_assoc]

theorem crossed_sum (W Z : E →L[ℝ] E) :
    ‖vec (W*adjoint Z + Z*adjoint W)‖^2 ≤ 4*⟪vec (rg W),vec (rg Z)⟫ := by
  rw [vec_add]
  refine (norm_pair_sq _ _).trans ?_
  rw [crossed,crossed,real_inner_comm (vec (rg Z))]
  linarith

theorem lg_add (W Z : E →L[ℝ] E) :
    lg (W+Z) = lg W+lg Z + (W*adjoint Z+Z*adjoint W) := by
  rw [lg,lg,lg,map_add,add_mul,mul_add,mul_add]
  abel

theorem lg_sub (W Z : E →L[ℝ] E) :
    lg (W-Z) = lg W+lg Z - (W*adjoint Z+Z*adjoint W) := by
  rw [lg,lg,lg,map_sub,sub_mul,mul_sub,mul_sub]
  abel

theorem rg_sum (W Z : E →L[ℝ] E) :
    rg (W+Z)+rg (W-Z) = (rg W+rg Z) + (rg W+rg Z) := by
  simp only [rg,map_add,map_sub,add_mul,mul_add,sub_mul,mul_sub]
  abel

end

/-! A deterministic two-sign inequality with two accumulated Gram matrices. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def potential (W Z T : E →L[ℝ] E) : ℝ :=
  ‖vec (lg T + W)‖^2 + 2*‖vec Z‖^2 + 4*⟪vec Z,vec (rg T)⟫

omit [FiniteDimensional ℝ E] in
theorem sign_square (x y : F) : ‖x+y‖^2+‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem left_step (W Z T : E →L[ℝ] E) :
    ‖vec (lg (T+Z) + W)‖^2 + ‖vec (lg (T-Z) + W)‖^2 ≤
      2*‖vec (lg T + (lg Z + W))‖^2 + 8*⟪vec (rg Z),vec (rg T)⟫ := by
  rw [lg_add,lg_sub,add_right_comm _ (T*adjoint Z+Z*adjoint T),
    sub_add_eq_add_sub,add_assoc (lg T) (lg Z),vec_add _ (T*adjoint Z+Z*adjoint T),
    vec_sub,sign_square,real_inner_comm (vec (rg T)) (vec (rg Z))]
  linarith only [crossed_sum T Z]

theorem right_step (W Z T : E →L[ℝ] E) :
    ⟪vec W,vec (rg (T+Z))⟫ + ⟪vec W,vec (rg (T-Z))⟫ =
       2*(⟪vec W,vec (rg T)⟫+⟪vec W,vec (rg Z)⟫) := by
  have h := congrArg (fun X => ⟪vec W,vec X⟫) (rg_sum T Z)
  simp only [vec_add,inner_add_right] at h
  rw [two_mul]
  exact h

theorem potential_step (W M Z T : E →L[ℝ] E) :
    potential W M (T+Z) + potential W M (T-Z) ≤
      2*potential (lg Z+W) (rg Z+M) T := by
  unfold potential
  rw [vec_add (rg Z) M,norm_add_sq_real,inner_add_left,real_inner_comm (vec M) (vec (rg Z))]
  linarith only [left_step W Z T,right_step M Z T,sq_nonneg ‖vec (rg Z)‖]

end

/-! A pointwise rank inequality implies a bound on aggregate mass. Eliminate one sign at a time. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem zero_vec : vec (0 : E →L[ℝ] E) = 0 := by
  simp [vec]

theorem fourth_sum_shift (line : ∀ y ∈ D, a*‖vec (f y)‖^2 ≤ b*‖y‖^2+μ+‖vec (lg (f y))‖^2)
    (mem : ∀ i ∈ s, x i ∈ D) (u : F) (h : u ∈ D) :
    a*(‖vec (f u)‖^2+∑ i ∈ s, ‖vec (f (x i))‖^2) ≤
      b*(‖u‖^2+∑ i ∈ s, ‖x i‖^2)+μ +
        potential (∑ i ∈ s, lg (f (x i))) (∑ i ∈ s, rg (f (x i))) (f u) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simpa only [sum_empty,add_zero,potential,zero_vec,norm_zero,inner_zero_left,
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using line u h
  | @insert i s hi ih =>
    have sub : ∀ j ∈ s, x j ∈ D := fun j hj => mem j (mem_insert_of_mem hj)
    have e := mem i (mem_insert_self _ _)
    have l := ih sub _ (D.add_mem h e)
    have r := ih sub _ (D.sub_mem h e)
    rw [map_add,vec_add] at l
    rw [map_sub,vec_sub] at r
    simp only [sum_insert hi]
    linarith only [l,r,potential_step (∑ j ∈ s, lg (f (x j))) (∑ j ∈ s, rg (f (x j)))
      (f (x i)) (f u),congrArg (a*·) (sign_square (vec (f u)) (vec (f (x i)))),
      congrArg (b*·) (sign_square u (x i))]

theorem fourth_sum (line : ∀ y ∈ D, a*‖vec (f y)‖^2 ≤ b*‖y‖^2+μ+‖vec (lg (f y))‖^2)
    (mem : ∀ i ∈ s, x i ∈ D) :
    a*(∑ i ∈ s, ‖vec (f (x i))‖^2) ≤
      b*(∑ i ∈ s, ‖x i‖^2)+μ +
      (‖vec (∑ i ∈ s, lg (f (x i)))‖^2 + 2*‖vec (∑ i ∈ s, rg (f (x i)))‖^2) := by
  simpa only [map_zero,zero_vec,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,
    potential,lg,rg,mul_zero,zero_mul,inner_zero_right,add_zero]
    using fourth_sum_shift line mem 0 D.zero_mem

end

/-! Quadratic estimates for both sums of marginal Gram matrices. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem lg_inner (W T : E →L[ℝ] E) :
    ⟪vec (lg W),vec T⟫ = ⟪vec W,vec (T*W)⟫ := by
  rw [vec_trace,lg_adjoint,vec_trace,lg,mul_assoc,realTr_comm W,mul_assoc]

theorem lg_bound (W T : E →L[ℝ] E) :
    ⟪vec (lg W),vec T⟫ ≤ ‖T‖*‖vec W‖^2 := by
  have b := first_norm (vec W) T
  rw [firstOp,mat_vec] at b
  rw [lg_inner]
  exact ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))).trans_eq (by ring)

theorem rg_bound (W T : E →L[ℝ] E) :
    ⟪vec (rg W),vec T⟫ ≤ ‖T‖*‖vec W‖^2 := by
  have b := lg_bound (adjoint W) T
  rw [lg,adjoint_adjoint,vec_adjoint] at b
  exact b

theorem vec_total (s : Finset I) (w : I → (E →L[ℝ] E)) :
    vec (∑ i ∈ s, w i) = ∑ i ∈ s, vec (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_vec]
  | @insert i s h ih => rw [sum_insert h,vec_add,ih,sum_insert h]

theorem gram_sum (w : I → (E →L[ℝ] E)) (f : (E →L[ℝ] E) → E →L[ℝ] E)
    (b : ∀ X T, ⟪vec (f X),vec T⟫ ≤ ‖T‖*‖vec X‖^2)
    (cap : ‖∑ i ∈ s, f (w i)‖ ≤ α) :
    ‖vec (∑ i ∈ s, f (w i))‖^2 ≤ α*(∑ i ∈ s, ‖vec (w i)‖^2) := by
  rw [← real_inner_self_eq_norm_sq,mul_sum]
  conv => lhs; lhs; rw [vec_total]
  rw [sum_inner]
  exact sum_le_sum fun i _ => (b _ _).trans
    (mul_le_mul_of_nonneg_right cap (sq_nonneg _))

end

/-! Projecting onto the approximating image turns rank control into a pointwise fourth moment inequality. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem proj_sq (P : Submodule ℝ E) : P.starProjection * P.starProjection = P.starProjection := by
  ext x
  exact starProjection_eq_self_iff.mpr (proj_mem P x)

theorem proj_hs (P : Submodule ℝ E) : ‖vec P.starProjection‖ ≤ √(finrank ℝ P:ℝ) := by
  have a := rows_bound P P.starProjection
  rw [proj_sq] at a
  exact a.trans (mul_le_of_le_one_right (by positivity) P.starProjection_norm_le)

theorem gproject (P : Submodule ℝ E) (W : E →L[ℝ] E) :
    ⟪vec (lg W),vec P.starProjection⟫ = ‖vec (P.starProjection*W)‖^2 := by
  rw [lg_inner,vec_trace,vec_square,transpose_mul,proj_adj,mul_assoc,
    ← mul_assoc P.starProjection,proj_sq]

theorem proj_decomp (P : Submodule ℝ E) (W : E →L[ℝ] E) :
    ‖vec W‖^2 = ‖vec (P.starProjection*W)‖^2 + ‖vec (Pᗮ.starProjection*W)‖^2 := by
  rw [← gproject,← gproject,lg_inner,lg_inner,
    show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
    sub_mul,one_mul,vec_sub,inner_sub_right,real_inner_self_eq_norm_sq]
  ring

theorem ApproxRank.quadratic (h : ApproxRank W r δ) :
    ‖vec W‖^2 ≤ √(r:ℝ)*‖vec (lg W)‖ + δ^2 := by
  obtain ⟨P,Z,rank,mem,n⟩ := h
  have e : Pᗮ.starProjection*Z = 0 := by
    ext x
    exact proj_zero (mem _)
  have m := left_hs Pᗮ (W-Z)
  rw [mul_sub,e,sub_zero] at m
  rw [proj_decomp P W,← gproject,mul_comm]
  exact add_le_add ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((proj_hs P).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr rank))) (norm_nonneg _)))
    (pow_le_pow_left₀ (norm_nonneg _) (m.trans n) _)

end

/-! Scale and compress matrix approximants in Hilbert–Schmidt norm. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem ApproxRank.rescale (h : ApproxRank W r δ) (p : 0 ≤ a) :
    ApproxRank (a • W) r (δ*a) := by
  obtain ⟨P,Z,rank,mem,n⟩ := h
  refine ⟨P,a • Z,rank,fun v => P.smul_mem a (mem v),?_⟩
  rw [← smul_sub,vec_smul,norm_smul,Real.norm_of_nonneg p,mul_comm]
  exact mul_le_mul_of_nonneg_right n p

theorem ApproxRank.shrink (h : ApproxRank W r δ) (l : ‖Z‖ ≤ 1) (g : ‖T‖ ≤ 1) :
    ApproxRank (Z*W*T) r δ := by
  obtain ⟨P,O,rank,mem,n⟩ := h
  refine ⟨P.map Z.toLinearMap,Z*O*T,(Submodule.finrank_map_le _ _).trans rank,
    fun v => Submodule.mem_map.mpr ⟨_,mem (T v),rfl⟩,?_⟩
  rw [← sub_mul,← mul_sub]
  exact (vec_right_contraction _ g).trans ((vec_left_contraction l _).trans n)

def squash (Q : Submodule ℝ E) : (E ⊗[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun x := Q.starProjection * mat x * Q.starProjection
  map_add' _ _ := by rw [map_add,mul_add,add_mul]
  map_smul' _ _ := by rw [map_smul,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

theorem rank_all {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)}
    (h : ∀ x ∈ D, ‖x‖ ≤ 1 → ApproxRank (f x) r δ) (y : F) (hy : y ∈ D) :
    ApproxRank (f y) r (δ*‖y‖) := by
  have p : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases e : ‖y‖ = 0
    · simp [e]
    rw [inv_mul_cancel₀ e]
  have q := (h _ (D.smul_mem ‖y‖⁻¹ hy) p).rescale (norm_nonneg y)
  rw [← map_smul] at q
  by_cases e : y = 0
  · simpa only [e,smul_zero] using q
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr e)] at q

end

/-! A fourth-moment bound for the total energy of any family in a subspace of approximately small rank. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem rank_line (h : ApproxRank W r (δ*b)) (ap : 0 ≤ α) :
    6*α*‖vec W‖^2 ≤ 6*α*δ^2*b^2 + 9*α^2*r + ‖vec (lg W)‖^2 := by
  have u := mul_le_mul_of_nonneg_left h.quadratic ap
  have v := sq_nonneg (3*α*√(r:ℝ)-‖vec (lg W)‖)
  have d := congrArg ((α^2)*·) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) r))
  linarith only [u,v,d]

variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem rank_mass (h : ∀ y ∈ D, ‖y‖ ≤ 1 → ApproxRank (f y) r δ)
    (mem : ∀ i ∈ s, x i ∈ D) (ap : 0 < α)
    (left : ‖∑ i ∈ s, lg (f (x i))‖ ≤ α) (right : ‖∑ i ∈ s, rg (f (x i))‖ ≤ α) :
    ∑ i ∈ s, ‖vec (f (x i))‖^2 ≤ 2*δ^2*(∑ i ∈ s, ‖x i‖^2)+3*α*r := by
  have t := fourth_sum (f:=f) (fun y hy => rank_line (rank_all h y hy) ap.le) mem
  have l := gram_sum (fun i => f (x i)) lg lg_bound left
  have q := gram_sum (fun i => f (x i)) rg rg_bound right
  apply le_of_mul_le_mul_left _ ap
  linarith only [t,l,q]

end

/-! Use a common positive mass ceiling. This also covers an empty spectral sum. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem fourth_mass (h : ∀ y ∈ D, ‖y‖ ≤ 1 → ApproxRank (f y) r (9*δ))
    (mem : ∀ i ∈ s, x i ∈ D) (size : ∑ i ∈ s, ‖x i‖^2 ≤ μ)
    (pos : 0 < a) (small : √(r:ℝ) ≤ δ*√a) (mp : 0 < μ)
    (left : a*‖∑ i ∈ s, lg (f (x i))‖ ≤ 3*μ)
    (right : a*‖∑ i ∈ s, rg (f (x i))‖ ≤ 3*μ) :
    ∑ i ∈ s, ‖vec (f (x i))‖^2 ≤ 171*δ^2*μ := by
  have bounds := rank_mass h mem (show 0 < 3*μ/a by positivity)
    ((le_div_iff₀' pos).mpr left) ((le_div_iff₀' pos).mpr right)
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) small 2
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt pos.le] at q
  have b : 3*(3*μ/a)*r ≤ 9*δ^2*μ := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_right q mp.le]
  linarith only [bounds,b,mul_le_mul_of_nonneg_left size (sq_nonneg δ)]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
