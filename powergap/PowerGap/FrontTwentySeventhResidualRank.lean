/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRankConclusion

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The spectral cut of StableCut.lean with an exact range constraint and explicit rank bound. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem support_cut {θ : ℝ} (q : Below W Q θ)
    (symm : W.toLinearMap.IsSymmetric)
    (support : ∀ x, W x ∈ Pᗮ)
    (moves : Fixed D id W ε)
    (gp : 0 < g) (tp : 0 ≤ θ) :
    ∃ R : Submodule ℝ E, R ≤ Pᗮ ∧ finrank ℝ R ≤ finrank ℝ Q ∧
      Below W R (θ+(finrank ℝ E:ℝ)*g) ∧
      Fixed D id R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*ε)) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  rw [Fintype.card_fin] at bound

  refine ⟨axis b u,?_,small,(fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy),?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    have y := support (b i)
    rw [d.eval] at y
    have z : a i ≠ 0 := by linarith [high i hi]
    have f := Pᗮ.smul_mem (a i)⁻¹ y
    rwa [inv_smul_smul₀ z] at f
  intro V hv
  have h := d.cut (X:=op V) sep gp (moves V hv)
  rwa [Fintype.card_fin] at h

end

/-! A singular-value bound on the complement of an approximate low-rank operator. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem left_gram (W : E →L[ℝ] E) (x : E) :
    ⟪(W*adjoint W) x,x⟫ = ‖adjoint W x‖^2 := by
  change ⟪W (adjoint W x),x⟫ = _
  rw [← adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem restricted_zero (image : ∀ x, Z x ∈ Q) (hx : x ∈ Qᗮ) :
    adjoint Z x = 0 := by
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [adjoint_inner_left]
  exact (mem_orthogonal' _ _).mp hx _ (image _)

theorem gram_low (h : RankError W r δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Below (W*adjoint W) Q (δ^2) := by
  obtain ⟨Q,Z,k,f,z⟩ := h
  refine ⟨Q,k,?_⟩
  intro x hx
  have m := ((adjoint (W-Z)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((adjoint.norm_map _).le.trans z) (norm_nonneg _))
  rw [map_sub,sub_apply,restricted_zero f hx,sub_zero] at m
  rw [left_gram,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) m 2

theorem gram_residual (p : 0 ≤ ε) (small : δ ≤ ε^2)
    (low : Below (W*adjoint W) Q δ) : ‖Qᗮ.starProjection*W‖ ≤ ε := by
  rw [← adjoint.norm_map,transpose_mul,proj_adj]
  apply opNorm_le_bound _ p
  intro x
  have h := (low _ (proj_mem Qᗮ x)).trans
    (mul_le_mul_of_nonneg_right small (sq_nonneg _))
  rw [left_gram,← mul_pow] at h
  exact (le_of_sq_le_sq h (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Qᗮ.norm_starProjection_apply_le x) p)

end

/-! An almost invariant low-rank image inside the exact support. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem gram_projection (a : RankError W r δ) (norm : ‖W‖ ≤ 7)
    (support : ∀ x, W x ∈ Pᗮ) (move : Fixed D id W η) (pos : 0 < g)
    (ep : 0 ≤ ε) (tiny : δ^2+(finrank ℝ E:ℝ)*g ≤ ε^2) :
    ∃ Q : Submodule ℝ E, Q ≤ Pᗮ ∧ finrank ℝ Q ≤ r ∧
      Fixed D id Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(14*η))) ∧
      ‖Qᗮ.starProjection * W‖ ≤ ε := by
  obtain ⟨S,s,u⟩ := gram_low a
  have sym : (W*adjoint W).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪W (adjoint W x),y⟫ = ⟪x,W (adjoint W y)⟫
    rw [← W.adjoint_inner_right,← W.adjoint_inner_left]
  have mov : Fixed D id (W*adjoint W) (14*η) := by
    intro X hx
    exact (commError_mul (move _ hx) ((commError_adjoint W _).le.trans (move _ hx))
      norm ((adjoint.norm_map _).le.trans norm)).trans_eq (by ring)
  obtain ⟨T,v,h,l,f⟩ := support_cut u sym (fun x => support (adjoint W x))
    mov pos (sq_nonneg _)
  exact ⟨T,v,h.trans s,f,gram_residual ep tiny l⟩

theorem rank_left (a : RankError W r δ) (small : ‖Z‖ ≤ 1) :
    RankError (Z*W) r δ := by
  obtain ⟨Q,V,rk,h,n⟩ := a
  refine ⟨Q.map Z.toLinearMap,Z*V,(finrank_map_le _ _).trans rk,
    fun x => ⟨V x,h x,rfl⟩,?_⟩
  rw [← mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) small).trans n)

end

/-! The scalar term is bounded by the original norm and the rank deficiency. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem residual_norm (a : RankError (W-M) r δ) (m : Scaled M)
    (dim : 4*r ≤ finrank ℝ E) (wn : ‖vec W‖ ≤ 1) (small : √(finrank ℝ E:ℝ)*δ ≤ 1) :
    ‖vec M‖ ≤ 6 ∧ ‖M‖ ≤ 6 ∧ ‖W-M‖ ≤ 7 := by
  obtain ⟨Q,Z,k,range,f⟩ := a
  have e := (vec_small f).trans small
  rw [vec_sub,vec_sub,sub_sub,add_comm (vec M),norm_sub_rev] at e
  have u : ‖vec (Z+M)‖ ≤ 2 := by
    rw [vec_add]
    linarith only [e,wn,norm_sub_norm_le (vec Z + vec M) (vec W)]
  have z := low_hs m range (by omega) u
  have b := norm_sub_le (vec (Z+M)) (vec Z)
  rw [vec_add,add_sub_cancel_left] at b
  rw [vec_add] at u
  have ml : ‖vec M‖ ≤ 6 := by linarith only [b,z,u]
  have h := (norm_lt_vec M).trans ml
  have v := (norm_lt_vec W).trans wn
  exact ⟨ml,h,(norm_sub_le _ _).trans (by linarith)⟩

end

/-! After removing a fixed subspace, the matrix error has an almost fixed image orthogonal to that subspace. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}

theorem residual_cut (h : RankError (W-M) r δ) (m : Scaled M)
    (dim : 4*r ≤ finrank ℝ E) (wn : ‖vec W‖ ≤ 1) (small : √(finrank ℝ E:ℝ)*δ ≤ 1)
    (field : ∀ X ∈ D, M*op X = op X*M) (move : Fixed D id W η)
    (fixed : Fixed D id P.starProjection η)
    (pos : 0 < g) (ep : 0 ≤ ε) (tiny : δ^2+(finrank ℝ E:ℝ)*g ≤ ε^2) :
    ∃ Q : Submodule ℝ E, Q ≤ Pᗮ ∧ finrank ℝ Q ≤ r ∧
      Fixed D id Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(14*(8*η)))) ∧
      ‖Qᗮ.starProjection * (Pᗮ.starProjection * (W-M))‖ ≤ ε := by
  have wf := (residual_norm h m dim wn small).2.2
  refine gram_projection (rank_left h Pᗮ.starProjection_norm_le)
    ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans wf))
    (fun x => proj_mem Pᗮ ((W-M) x)) ?_ pos ep tiny
  intro X hx
  have f : commError Pᗮ.starProjection X ≤ η := by
    rw [commError,opposite,norm_sub_rev]
    exact fixed _ hx
  have e : commError (W-M) X ≤ η := by
    rw [commError,sub_mul,mul_sub,field X hx,sub_sub_sub_cancel_right]
    exact move _ hx
  exact (commError_mul f e Pᗮ.starProjection_norm_le wf).trans_eq (by ring)

end

/-! Choosing the gap and allowance for the range cut. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {a d : ℝ}

theorem residual_scale (big : 80000 ≤ a) (dp : 0 ≤ d) (dim : d ≤ a)
    (pos : 0 ≤ δ) (b : δ ≤ (a^12)⁻¹) (ep : 0 ≤ η) :
    √d * δ ≤ 1 ∧ δ^2 + d*(a^8)⁻¹ ≤ ((a^3)⁻¹)^2 ∧
    d^2 * (((a^8)⁻¹)⁻¹ * (14*(8*(a*η)))) ≤ a^12*η := by
  have one : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  refine ⟨?_,?_,?_⟩
  · have s : √d ≤ a := Real.sqrt_le_iff.mpr
      ⟨ap.le,dim.trans (le_self_pow₀ one (by decide))⟩
    exact (mul_le_mul (s.trans (le_self_pow₀ one (by decide : 12 ≠ (0:ℕ)))) b pos
      (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  · refine (add_le_add (pow_le_pow_left₀ pos b 2)
      (mul_le_mul_of_nonneg_right dim (by positivity))).trans ?_
    field_simp
    have z := mul_le_mul_of_nonneg_left (by linarith : 2 ≤ a)
      (by positivity : 0 ≤ a^17)
    linarith only [z,one_le_pow₀ (n:=17) one]
  · rw [inv_inv]
    calc
      _ ≤ a^2*(a^8*(14*(8*(a*η)))) := by gcongr
      _ = 112*(a^11*η) := by ring
      _ ≤ a*(a^11*η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end

/-! The amount of time between cuts dominates the changes of all the reduced matrices. -/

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

def testScale (t : ℕ) := tower t 1000

theorem FieldData.test_room (z : FieldData t p s B J K η) :
    80000 ≤ testScale t ∧ (finrank ℝ E:ℝ) ≤ testScale t ∧
      (testScale t)^12 ≤ rankStep t ∧
      4*(tower t 26268770)⁻¹ ≤ (testScale t ^ 12)⁻¹ ∧
      4*(8*t^70405000) ≤ finrank ℝ E := by
  have a := z.big
  have b : 6000001 ≤ t := by omega
  have tp := z.room.1
  have big : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  refine ⟨big,?_,tower_raise b (by decide) (by omega),?_,?_⟩
  · have e : t^71300000 ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    unfold testScale tower
    exact_mod_cast z.dim.trans (e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (1000:ℕ)))))
  · have e : testScale t ^ 13 ≤ tower t 26268770 := tower_raise b (by decide) (by omega)
    have x : 4 ≤ testScale t ^ 1 := by rw [pow_one]; linarith
    have f := one_div_le_one_div_of_le (show 0 < testScale t ^ 13 by positivity) e
    rw [one_div,one_div] at f
    exact (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 4)).trans
      (pay_inv ap x (by decide))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right tp (by decide)).trans z.high.le))

end

/-! A rank improvement on the large complement for every almost scalar operator. -/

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

theorem Selected.rank_error (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (m : Scaled M) (field : ∀ X ∈ relatives v B, M*op X = op X*M)
    (a : RankError (W-M) (8*t^70405000) (4*(tower t 26268770)⁻¹)) :
    RankError (Pᗮ.starProjection*(W-M)) (t^44355000) ((testScale t)^3)⁻¹ := by
  obtain ⟨big,dim,step,small,room⟩ := z.test_room
  have p := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  have pos := tower_pos t 26268770
  obtain ⟨root,gap,fee⟩ := residual_scale big (Nat.cast_nonneg _) dim
    (by positivity) small p
  have fp : Fixed (relatives v B) id P.starProjection (testScale t * rankTime t k η i) :=
    fun _ h => (d.fixed _ (rel_sub sub.1 h)).trans (le_mul_of_one_le_left p (by linarith))
  obtain ⟨Q,h,r,f,w⟩ := residual_cut a m room n root field move fp
    (by positivity) (by positivity) gap
  have e := fee.trans (mul_le_mul_of_nonneg_right step p)
  exact rankError_proj (d.small z cap stop sub h (by omega) (fun _ x => (f _ x).trans e)) w

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
