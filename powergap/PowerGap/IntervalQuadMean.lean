/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalMatFrame
public import PowerGap.PilotPrelude

/-! A sharp bound for testing a tensor against a matrix supported on a small space of rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {D Y : E →L[ℝ] E}
  {ι : Type} [Fintype ι]

theorem vec_add (D Y : E →L[ℝ] E) : vec (D+Y) = vec D + vec Y := by
  apply mat_injective
  rw [map_add,mat_vec,mat_vec,mat_vec]

theorem vec_sub (D Y : E →L[ℝ] E) : vec (D-Y) = vec D - vec Y := by
  apply mat_injective
  rw [map_sub,mat_vec,mat_vec,mat_vec]

theorem vec_smul (D : E →L[ℝ] E) (a : ℝ) : vec (a • D) = a • vec D := by
  apply mat_injective
  rw [map_smul,mat_vec,mat_vec]

theorem vec_inner (D : E →L[ℝ] E) (x y : E) :
    ⟪vec D,x ⊗ₜ[ℝ] y⟫ = ⟪adjoint D x,y⟫ := by
  rw [← mat_inner,mat_vec,adjoint_inner_left,real_inner_comm]

theorem rows_formula (P : Submodule ℝ E) (b : OrthonormalBasis ι ℝ P) (D : E →L[ℝ] E) :
    vec (P.starProjection*D) = ∑ i, ((b i):E) ⊗ₜ[ℝ] (adjoint D (b i)) := by
  apply mat_injective
  rw [mat_vec,map_sum]
  ext v
  rw [_root_.sum_apply]
  simp only [mat_pure,rankOne_apply,adjoint_inner_left]
  change ((P.orthogonalProjectionOnto (D v)):E) = _
  conv => lhs; rw [← b.sum_repr' (P.orthogonalProjectionOnto (D v))]
  have eq (i) : ⟪b i,P.orthogonalProjectionOnto (D v)⟫ = ⟪(b i:E),D v⟫ := by
    rw [← P.adjoint_subtypeL,adjoint_inner_right]
    rfl
  simp only [eq,Submodule.coe_sum,Submodule.coe_smul_of_tower]

theorem rows_sq (P : Submodule ℝ E) (b : OrthonormalBasis ι ℝ P) (D : E →L[ℝ] E) :
    ‖vec (P.starProjection*D)‖^2 = ∑ i, ‖adjoint D (b i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; rw [rows_formula P b]
  rw [inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [vec_inner,transpose_mul,proj_adj]
  change ⟪adjoint D (P.starProjection (b i)),adjoint D (b i)⟫ = _
  rw [starProjection_mem_subspace_eq_self,real_inner_self_eq_norm_sq]

theorem rows_bound (P : Submodule ℝ E) (D : E →L[ℝ] E) :
    ‖vec (P.starProjection*D)‖ ≤ √(finrank ℝ P : ℝ)*‖D‖ := by
  let b := stdOrthonormalBasis ℝ P
  apply le_of_sq_le_sq _ (by positivity)
  rw [rows_sq P b,mul_pow,Real.sq_sqrt (by positivity)]
  have h (i) (_ : i ∈ univ) : ‖adjoint D (b i)‖^2 ≤ ‖D‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((adjoint D).le_opNorm (b i)).trans_eq (by
      rw [adjoint.norm_map,norm_coe,b.orthonormal.norm_eq_one,mul_one])
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum h

theorem rows_test (m : ∀ v, Y v ∈ P) (D : E →L[ℝ] E) :
    |⟪vec Y,vec D⟫| ≤ ‖vec Y‖*(√(finrank ℝ P : ℝ)*‖D‖) := by
  let b := stdOrthonormalBasis ℝ E
  have e : ⟪vec Y,vec D⟫ = ⟪vec Y,vec (P.starProjection*D)⟫ := by
    rw [pair_inner b,pair_inner b,mat_vec,mat_vec,mat_vec]
    apply sum_congr rfl
    intro i _
    change ⟪Y (b i), D (b i)⟫ = ⟪Y (b i), P.starProjection (D (b i))⟫
    have f : P.starProjection (Y (b i)) = Y (b i) :=
      starProjection_mem_subspace_eq_self (⟨_,m _⟩ : P)
    rw [← P.starProjection.adjoint_inner_left,proj_adj,f]
  rw [e,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (rows_bound _ _) (norm_nonneg _))

end BGT.Gap.Power.Rotations.Interval
end

/-! A linear combination of the scalar list has all singular values equal. The statement includes the degenerate lists with one or both units zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D J K : E →L[ℝ] E}

def Scaled (D : E →L[ℝ] E) := ∃ a : ℝ, 0 ≤ a ∧ adjoint D*D = a • 1

theorem Imaginary.scaled (j : Imaginary J) : Scaled J :=
  ⟨1,zero_le_one,by rw [j.gram,one_smul]⟩

theorem scaled_zero : Scaled (0 : E →L[ℝ] E) :=
  ⟨0,le_rfl,by rw [mul_zero,zero_smul]⟩

theorem adj_id : adjoint (1 : E →L[ℝ] E) = 1 := by rw [← star_eq_adjoint,star_one]

theorem scaled_one : Scaled (1 : E →L[ℝ] E) :=
  ⟨1,zero_le_one,by simp [adj_id]⟩

theorem Scaled.smul (h : Scaled D) (c : ℝ) : Scaled (c • D) := by
  obtain ⟨a,p,k⟩ := h
  refine ⟨c^2*a,by positivity,?_⟩
  rw [map_smulₛₗ,smul_mul_assoc,mul_smul_comm,k,smul_smul,smul_smul,sq]
  simp [mul_assoc]

theorem Scaled.add (j : Scaled J) (k : Scaled K) (cross : adjoint J*K = -(adjoint K*J)) :
    Scaled (J+K) := by
  obtain ⟨a,p,e⟩ := j
  obtain ⟨b,q,f⟩ := k
  refine ⟨a+b,add_nonneg p q,?_⟩
  rw [map_add,add_mul,mul_add,mul_add,cross,e,f,add_smul]
  abel

theorem Scaled.blend (j : Scaled J) (k : Scaled K)
    (sj : adjoint J = -J) (sk : adjoint K = -K)
    (anti : K*J = -(J*K)) (a b : ℝ) :
    Scaled (a • J+b • K) ∧ adjoint (a • J+b • K) = -(a • J+b • K) := by
  have l : adjoint (a • J) = -(a • J) := by rw [map_smulₛₗ,sj]; simp
  have r : adjoint (b • K) = -(b • K) := by rw [map_smulₛₗ,sk]; simp
  refine ⟨(j.smul a).add (k.smul b) ?_,by rw [map_add,l,r]; abel⟩
  rw [l,r,neg_mul,neg_mul,neg_neg,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    mul_smul_comm,anti,smul_neg,smul_neg,smul_comm]

theorem Scaled.plus_real (j : Scaled J) (sj : adjoint J = -J) (a : ℝ) :
    Scaled (a • (1 : E →L[ℝ] E) + J) := by
  apply (scaled_one.smul a).add j
  rw [sj,map_smulₛₗ,adj_id,smul_mul_assoc,mul_smul_comm]
  simp

theorem ScalarList.scaled (h : ScalarList J K) (a b c d : ℝ) :
    Scaled (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K)) := by
  rcases h with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,anti⟩
  · simpa using (scaled_one (E := E)).smul a
  · simpa using ((Imaginary.scaled j).smul b).plus_real
      (by rw [map_smulₛₗ,j.skew]; simp) a
  obtain ⟨w,sw⟩ := (Imaginary.scaled j).blend (Imaginary.scaled k) j.skew k.skew anti b c
  have m := j.pair k (by rw [anti,neg_neg])
  have l : J*K*J = -(J*(J*K)) := by rw [mul_assoc,anti,mul_neg]
  have r : J*K*K = -(K*(J*K)) := by rw [← mul_assoc K J K,anti,neg_mul,neg_neg]
  have e : J*K*(b • J+c • K) = -((b • J+c • K)*(J*K)) := by
    rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,l,r]
    simp [add_comm]
  obtain ⟨x,sx⟩ := w.blend (Imaginary.scaled m) sw m.skew e 1 d
  rw [one_smul] at x sx
  rw [add_assoc (a • _),add_assoc (a • _)]
  exact x.plus_real sx a

theorem Scaled.hs (h : Scaled D) :
    √(finrank ℝ E:ℝ)*‖D‖ ≤ ‖vec D‖ := by
  obtain ⟨a,p,e⟩ := h
  have norm : ‖D‖^2 ≤ a := by
    rw [← norm_gram,e,norm_smul,Real.norm_of_nonneg p]
    exact mul_le_of_le_one_right p (opNorm_le_bound _ zero_le_one fun v => by simp)
  let b := stdOrthonormalBasis ℝ E
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [vec_norm b,mul_pow,Real.sq_sqrt (by positivity)]
  have step (i) (_ : i ∈ univ) : ‖D‖^2 ≤ ‖D (b i)‖^2 := by
    apply norm.trans
    rw [← real_inner_self_eq_norm_sq,← D.adjoint_inner_left]
    change _ ≤ ⟪(adjoint D*D) (b i),b i⟫
    rw [e,smul_apply,real_inner_smul_left]
    change _ ≤ a*⟪b i,b i⟫
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum step

end BGT.Gap.Power.Rotations.Interval
end

/-! Testing a scalar approximation on a harmonic pair. A small first marginal is enough to handle every exceptional range separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M Z D J K : E →L[ℝ] E} {P : Submodule ℝ E}
  {Y T : E ⊗[ℝ] E} {r : ℕ} {δ β : ℝ}

theorem Scaled.angle (a : Scaled M) (range : ∀ v, Z v ∈ P)
    (dim : 4*finrank ℝ P ≤ finrank ℝ E) :
    2*|⟪vec Z,vec M⟫| ≤ ‖vec Z‖*‖vec M‖ := by
  have root : 2*√(finrank ℝ P:ℝ) ≤ √(finrank ℝ E:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast dim
  have k := (mul_le_mul_of_nonneg_right root (norm_nonneg M)).trans a.hs
  refine (mul_le_mul_of_nonneg_left (rows_test range M) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_left_comm,← mul_assoc 2]
  exact mul_le_mul_of_nonneg_left k (norm_nonneg _)

theorem low_hs (a : Scaled M) (range : ∀ v, Z v ∈ P)
    (dim : 4*finrank ℝ P ≤ finrank ℝ E) (norm : ‖vec (Z+M)‖ ≤ 2) :
    ‖vec Z‖ ≤ 4 := by
  have h := a.angle range dim
  have e := pow_le_pow_left₀ (norm_nonneg _) norm 2
  rw [vec_add,norm_add_sq_real] at e
  nlinarith only [h,e,neg_le_abs ⟪vec Z,vec M⟫,sq_nonneg (‖vec Z‖-‖vec M‖)]

theorem vec_small (h : ‖D‖ ≤ δ) : ‖vec D‖ ≤ √(finrank ℝ E:ℝ)*δ := by
  have p := (norm_nonneg _).trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (vec_bound D).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity))

def PairHarmonic (J K : E →L[ℝ] E) (T : E ⊗[ℝ] E) :=
  ∀ a b c d : ℝ, ⟪vec (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K)),T⟫ = 0

theorem RankError.pair (m : Scaled M) (a : RankError (mat Y-M) r δ)
    (yn : ‖Y‖ ≤ 1) (tn : ‖T‖ ≤ 1) (kill : ⟪vec M,T⟫ = 0)
    (dim : 4*r ≤ finrank ℝ E) (fit : √(finrank ℝ E:ℝ)*δ ≤ 1) :
    |⟪Y,T⟫| ≤ 4*(√(r:ℝ)*‖mat T‖) + √(finrank ℝ E:ℝ)*δ := by
  obtain ⟨P,Z,k,range,e⟩ := a
  let W := mat Y-M-Z
  have err : ‖vec W‖ ≤ √(finrank ℝ E:ℝ)*δ := vec_small e
  have eq : Y = vec Z + vec M + vec W := by
    rw [show W = mat Y-M-Z by rfl,vec_sub,vec_sub,vec_mat]
    abel
  have h : ‖vec (Z+M)‖ ≤ 2 := by
    rw [vec_add,eq_sub_of_add_eq eq.symm]
    exact (norm_sub_le Y (vec W)).trans ((add_le_add yn (err.trans fit)).trans_eq (by norm_num))
  have z := low_hs m range (by omega) h
  have term : |⟪vec Z,T⟫| ≤ 4*(√(r:ℝ)*‖mat T‖) := by
    have l := rows_test range (mat T)
    rw [vec_mat] at l
    exact l.trans (mul_le_mul z (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast k)) (norm_nonneg _)) (by positivity) (by norm_num))
  rw [eq,inner_add_left,inner_add_left,kill,add_zero]
  refine (abs_add_le _ _).trans (add_le_add term ?_)
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) tn).trans err)

theorem Fits.pair (m : ScalarList J K) (a : Fits (mat Y) J K r δ)
    (yn : ‖Y‖ ≤ 1) (tn : ‖T‖ ≤ 1) (kill : PairHarmonic J K T)
    (dim : 4*(8*r) ≤ finrank ℝ E) (fit : √(finrank ℝ E:ℝ)*(4*δ) ≤ 1) :
    |⟪Y,T⟫| ≤ 4*(√(↑(8*r:ℕ):ℝ)*‖mat T‖) + √(finrank ℝ E:ℝ)*(4*δ) := by
  obtain ⟨a,b,c,d,e⟩ := a
  exact RankError.pair (ScalarList.scaled m a b c d) e yn tn (kill a b c d) dim fit

end BGT.Gap.Power.Rotations.Interval
end

/-! A large eigenvalue of a positive operator of trace at most one is witnessed by a unit vector in a small almost invariant spectral subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {g θ ε : ℝ} {A : I → Rot E} {s : Finset I}
  {ι : Type} [Fintype ι] {a : ι → ℝ} {m : ℕ}

structure Covariance (D : E →L[ℝ] E) : Prop where
  symm : D.toLinearMap.IsSymmetric
  positive : ∀ x, 0 ≤ ⟪D x,x⟫
  trace : ∀ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
    ∑ i, ⟪D (b i),b i⟫ ≤ 1

theorem cut_top (gp : 0 < g) (p : 0 < θ) (pay : 1 ≤ m*θ)
    (nn : ∀ i, 0 ≤ a i) (trace : ∑ i, a i ≤ 1) :
    ∃ u : Finset ι, u.card ≤ m ∧ Separated u a g ∧
      ∀ i ∉ u, a i ≤ θ+(Fintype.card ι:ℝ)*g := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset ι := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  refine ⟨u,?_,?_,fun i hi => (low _ hi).trans (by linarith)⟩
  · have c : u.card*θ ≤ m*θ := by
      calc
        _ = ∑ _ ∈ u, θ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ u, a i := sum_le_sum fun i hi => by linarith [high _ hi]
        _ ≤ ∑ i, a i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
        _ ≤ _ := trace.trans pay
    exact_mod_cast (le_of_mul_le_mul_right c p)
  intro i hi j hj
  exact le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)

theorem Covariance.peak (c : Covariance D) (p : 0 < θ) (gp : 0 < g)
    (pay : 1 ≤ m*θ) (fixed : Fixed s A D ε) (large : θ+(finrank ℝ E:ℝ)*g < ‖D‖) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ m ∧
      Fixed s A P.starProjection ((finrank ℝ E:ℝ)^2 * (g⁻¹*ε)) ∧
      ∃ y ∈ P, ‖y‖ = 1 ∧ θ+(finrank ℝ E:ℝ)*g < ⟪D y,y⟫ := by
  obtain ⟨b,a,d⟩ := exists_diagonal c.symm
  have e (i) : ⟪D (b i),b i⟫ = a i := by
    rw [d.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one]
  have q (i) : 0 ≤ a i := (c.positive _).trans_eq (e i)
  have k := c.trace b
  simp only [e] at k
  obtain ⟨u,size,sep,lo⟩ := cut_top gp p pay q k
  rw [Fintype.card_fin] at lo
  refine ⟨axis b u,(axis_rank b u).le.trans size,fun i hi => ?_,?_⟩
  · have h := d.cut (X := op (A i)) sep gp (fixed i hi)
    rwa [Fintype.card_fin] at h
  have exists_i : ∃ i, θ+(finrank ℝ E:ℝ)*g < a i := by
    by_contra! h
    exact large.not_ge (diagonal_bound b b _ a d.eval (by positivity) (fun i => ⟨q i,h i⟩))
  obtain ⟨i,high⟩ := exists_i
  have hi : i ∈ u := by_contra fun z => high.not_ge (lo i z)
  exact ⟨b i,subset_span ⟨(⟨i,hi⟩:u),rfl⟩,b.orthonormal.norm_eq_one _,high.trans_eq (e i).symm⟩

end BGT.Gap.Power.Rotations.Interval
end

/-! Quantitative bounds for the two-slot covariance. The pairing error from an exceptional row space is smaller than the chosen spectral threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t i h k j m d : ℕ} {x β : ℝ}

def threshold (t : ℕ) : ℝ := (↑(t^890000:ℕ):ℝ)⁻¹

theorem threshold_pos (big : 6000001 ≤ t) : 0 < threshold t := by
  have tp : 0 < t := by omega
  unfold threshold
  positivity

theorem threshold_small (big : 6000001 ≤ t) : threshold t ≤ 1 := by
  have tp : 1 ≤ t := by omega
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (one_le_pow₀ tp : 1 ≤ t^890000))

theorem polynomial_le_tower (big : 6000001 ≤ t) (l : k ≤ 10000000) (j : ℕ) (large : 3 ≤ j) :
    (↑(t^k:ℕ):ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have room : k ≤ t^2 := by
    exact l.trans ((by decide : 10000000 ≤ (6000001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : t^k ≤ (2:ℕ)^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast b

theorem pair_rank (big : 6000001 ≤ t) (dim : t^2579996 ≤ d) :
    4*(8*t^(splitSize t d)) ≤ d := by
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big dim (by omega)))

theorem pair_tail (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    √(d:ℝ)*(4*(tower t 4)⁻¹) ≤ threshold t/2 := by
  have tp : 1 ≤ t := by omega
  have q : 8*t^3000001*t^890000 ≤ t^3890002 := by
    rw [mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans_eq (pow_succ' _ _).symm
  have hm : (8:ℝ)*↑(t^3000001:ℕ)*↑(t^890000:ℕ) ≤ tower t 4 :=
    le_trans (by exact_mod_cast q) (polynomial_le_tower big (by decide) 4 (by decide))
  have r : √(d:ℝ) ≤ (↑(t^3000001:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast dim.trans (le_self_pow₀ (one_le_pow₀ tp) (by decide : 2 ≠ 0))
  have p := tower_pos t 4
  unfold threshold
  field_simp
  linarith only [hm,mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (↑(t^890000:ℕ):ℝ))]

theorem pair_stability (big : 6000001 ≤ t) (dim : d ≤ t^3000001) (i h : ℕ) :
    (↑(d*d:ℕ):ℝ)^2 * (((tower t 3)⁻¹)⁻¹*(blockTrack t i h*tower t 318960)) ≤
      blockTrack t i h*tower t 319010 := by
  have e := (block_δ big i).le.trans (block_base big i h)
  let M := tower t 318960
  have m : 0 < M := tower_pos _ _
  have a : (↑(d*d:ℕ):ℝ) ≤ M := by
    have x := Nat.mul_le_mul dim dim
    rw [← pow_add] at x
    exact le_trans (Nat.cast_le.mpr x) (polynomial_le_tower big (by decide) _ (by decide))
  have b : tower t 3 ≤ M := by
    simpa only [pow_one] using
      (tower_raise big (by decide : 3 < 318960) (by omega : 1 ≤ t))
  rw [inv_inv]
  calc
    _ ≤ M^2*(M*(blockTrack t i h*M)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) a 2) (mul_le_mul_of_nonneg_right b
        (mul_nonneg e m.le)) (mul_nonneg (tower_pos _ _).le (mul_nonneg e m.le)) (sq_nonneg _)
    _ = blockTrack t i h * M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) e

end BGT.Gap.Power.Rotations.Interval
end

/-! The first marginal of a unit tensor is a positive contraction of trace one. The matrix identification is compatible with transposition, contractions and orthogonal changes of basis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open TensorProduct ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {v w : E ⊗[ℝ] F}

theorem mat_swap (v : E ⊗[ℝ] F) :
    mat (commIsometry ℝ E F v) = adjoint (mat v) := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [mat_inner,adjoint_inner_left,real_inner_comm _ x,mat_inner]
  exact (commIsometry ℝ E F).inner_map_map v (x ⊗ₜ[ℝ] y)

theorem mat_action (U : Rot E) (W : Rot F) (v : E ⊗[ℝ] F) (y : F) :
    mat (congrIsometry U W v) (W y) = U (mat v y) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨x,rfl⟩ := U.surjective z
  rw [mat_inner,U.inner_map_map,mat_inner]
  exact (congrIsometry U W).inner_map_map v (x ⊗ₜ[ℝ] y)

def marginal (v : E ⊗[ℝ] F) : E →L[ℝ] E := (mat v).comp (adjoint (mat v))

theorem marginal_inner (v : E ⊗[ℝ] F) (x y : E) :
    ⟪marginal v x,y⟫ = ⟪adjoint (mat v) x,adjoint (mat v) y⟫ := by
  rw [marginal,comp_apply,adjoint_inner_right]

theorem marginal_sq (v : E ⊗[ℝ] F) (x : E) :
    ⟪marginal v x,x⟫ = ‖adjoint (mat v) x‖^2 := by
  rw [marginal_inner,real_inner_self_eq_norm_sq]

theorem marginal_cov (h : ‖v‖ ≤ 1) : Covariance (marginal v) := by
  refine ⟨?_,fun x => (sq_nonneg _).trans_eq (marginal_sq v x).symm,?_⟩
  · intro x y
    change ⟪marginal v x,y⟫ = ⟪x,marginal v y⟫
    rw [real_inner_comm _ x,marginal_inner,marginal_inner,real_inner_comm]
  intro b
  simp only [marginal_sq,← mat_swap,← pair_norm b,LinearIsometryEquiv.norm_map]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow _)

theorem marginal_move (U : Rot E) (W : Rot F) (v : E ⊗[ℝ] F) :
    marginal (congrIsometry U W v) = act U (marginal v) := by
  have s : commIsometry ℝ E F (congrIsometry U W v) = congrIsometry W U (commIsometry ℝ E F v) := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  ext x
  obtain ⟨y,rfl⟩ := U.surjective x
  change mat (congrIsometry U W v) (adjoint (mat (congrIsometry U W v)) (U y)) =
    U (mat v (adjoint (mat v) (U.symm (U y))))
  rw [U.symm_apply_apply,← mat_swap,s,mat_action,mat_action,mat_swap]

theorem mat_slice (v : E ⊗[ℝ] F ⊗[ℝ] G) (y : F) (z : G) :
    mat (mat v z) y = mat (assocIsometry ℝ E F G v) (y ⊗ₜ[ℝ] z) := by
  apply ext_inner_right ℝ
  intro x
  rw [mat_inner,mat_inner,mat_inner]
  exact ((assocIsometry ℝ E F G).inner_map_map v (x ⊗ₜ[ℝ] y ⊗ₜ[ℝ] z)).symm

theorem rectangular_gram (D : E →L[ℝ] F) : ‖(adjoint D).comp D‖ = ‖D‖^2 := by
  refine le_antisymm ((opNorm_comp_le _ _).trans (by rw [adjoint.norm_map,sq])) ?_
  have bound : ‖D‖ ≤ √‖(adjoint D).comp D‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _),← real_inner_self_eq_norm_sq,
      ← D.adjoint_inner_left]
    have h : ‖((adjoint D).comp D) v‖ ≤ ‖(adjoint D).comp D‖*‖v‖ := ((adjoint D).comp D).le_opNorm _
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  simpa only [Real.sq_sqrt (norm_nonneg _)] using pow_le_pow_left₀ (norm_nonneg _) bound 2

theorem marginal_norm (v : E ⊗[ℝ] F) : ‖marginal v‖ = ‖mat v‖^2 := by
  have k := rectangular_gram (adjoint (mat v))
  rw [adjoint_adjoint,adjoint.norm_map] at k
  exact k

end BGT.Gap.Power.Rotations.Interval
end

/-! Normalize the contracting vector before estimating a large eigenvalue. A bound on the contraction then gives its square for the covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module TensorProduct ContinuousLinearMap
open scoped RealInnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem peak_vector (T : E ⊗[ℝ] F) (y : E) :
    ∃ z : F, ‖z‖ ≤ 1 ∧ ⟪marginal T y,y⟫ = |⟪y,mat T z⟫|^2 := by
  let x := adjoint (mat T) y
  have base : ⟪marginal T y,y⟫ = ‖x‖^2 := by
    rw [marginal,comp_apply,← adjoint_inner_right,real_inner_self_eq_norm_sq]
  by_cases h : x = 0
  · exact ⟨0,by simp,by simp [base,h]⟩
  have p := norm_pos_iff.mpr h
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne']
  rw [base,← adjoint_inner_left,real_inner_smul_right]
  change ‖x‖^2 = |‖x‖⁻¹*⟪x,x⟫|^2
  rw [real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ p.ne',sq_abs,sq]

end BGT.Gap.Power.Rotations.Interval
end

/-! Two-slot reduction of a nearly fixed harmonic tensor. All remaining slots are bundled into an arbitrary real Hilbert space with its own orthogonal action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open TensorProduct ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {v w : E ⊗[ℝ] F}

theorem marginal_lip (x : ‖v‖ ≤ 1) (y : ‖w‖ ≤ 1) :
    ‖marginal v-marginal w‖ ≤ 2*‖v-w‖ := by
  have d : ‖mat v-mat w‖ ≤ ‖v-w‖ := by rw [← map_sub]; exact mat_op _
  have eq : marginal v - marginal w =
      (mat v-mat w).comp (adjoint (mat v)) + (mat w).comp (adjoint (mat v - mat w)) := by
    rw [map_sub,sub_comp,comp_sub]
    unfold marginal
    abel
  rw [eq,two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((opNorm_comp_le _ _).trans ?_) ((opNorm_comp_le _ _).trans ?_)
  · rw [adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mat_op _).trans x)).trans d
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mat_op _).trans y)).trans d

theorem marginal_comm (x : ‖v‖ ≤ 1) (U : Rot E) (V : Rot F) :
    commError (marginal v) U ≤ 2*‖v-congrIsometry U V v‖ := by
  rw [commError_as_conjugate]
  change ‖marginal v - act U (marginal v)‖ ≤ _
  rw [← marginal_move U V]
  exact marginal_lip x (((congrIsometry U V).norm_map _).le.trans x)

theorem mat_slice_le (u : E ⊗[ℝ] F ⊗[ℝ] G) {z : G} (p : ‖z‖ ≤ 1) :
    ‖mat (mat u z)‖ ≤ ‖mat (assocIsometry ℝ E F G u)‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  rw [mat_slice]
  refine ((mat _).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_tmul]
  exact mul_le_of_le_one_right (norm_nonneg _) p

end BGT.Gap.Power.Rotations.Interval
end

/-! Finite product means and the elementary contractions for independent signs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped BigOperators

variable {I Ω : Type} [Fintype I] [DecidableEq I]

theorem mean_prod [Fintype Ω] (f : I → Ω → ℝ) :
    (univ.expect fun u : I → Ω => ∏ i, f i (u i)) =
      ∏ i, univ.expect (f i) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.prod_sum f]

omit [DecidableEq I] in
theorem mean_witness [Nonempty I] (f : I → ℝ) :
    ∃ i, f i ≤ univ.expect f := by
  have p : ∑ i, f i ≤ ∑ _i : I, univ.expect f := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_mul_expect]
  obtain ⟨i,_,a⟩ := exists_le_of_sum_le univ_nonempty p
  exact ⟨i,a⟩

def signAt (u : I → Bool) (i : I) : ℝ := if u i then 1 else -1

omit [DecidableEq I] [Fintype I] in
@[simp] theorem sign_sq (u : I → Bool) (i : I) : signAt u i * signAt u i = 1 := by
  unfold signAt
  split <;> simp

def flipAt (i : I) : (I → Bool) ≃ (I → Bool) :=
  let f := fun u : I → Bool => fun j => if i = j then !(u j) else u j
  have h : Function.Involutive f := by
    intro u
    funext j
    simp only [f]
    split <;> simp
  ⟨f,f,h,h⟩

omit [Fintype I] in
theorem flipAt_apply (u : I → Bool) (i j : I) :
    flipAt i u j = if i = j then !(u j) else u j := rfl

omit [Fintype I] in
@[simp] theorem sign_flip (u : I → Bool) (i : I) :
    signAt (flipAt i u) i = -signAt u i := by
  cases e : u i <;> simp [signAt,flipAt_apply,e]

omit [Fintype I] in
theorem sign_stay (u : I → Bool) {i j : I} (h : i ≠ j) :
    signAt (flipAt i u) j = signAt u j := by simp [signAt,flipAt_apply,h]

theorem mean_odd (i : I) (f : (I → Bool) → ℝ)
    (odd : ∀ u, f (flipAt i u) = -f u) : univ.expect f = 0 := by
  have p := Fintype.expect_equiv (flipAt i) (fun u => -f u) f (fun u => (odd u).symm)
  rw [expect_neg_distrib] at p
  linarith only [p]

theorem mean_sign {i j : I} (h : i ≠ j) :
    (univ.expect fun u : I → Bool => signAt u i * signAt u j) = 0 := by
  apply mean_odd i
  intro u
  rw [sign_flip,sign_stay _ h,neg_mul]

theorem fourth {i j k l : I} (ij : i ≠ j) (kl : k ≠ l) :
    (univ.expect fun u : I → Bool =>
      signAt u i * signAt u j * (signAt u k * signAt u l)) =
      (if i = k ∧ j = l then (1:ℝ) else 0)+(if i = l ∧ j = k then 1 else 0) := by
  by_cases a : i = k
  · subst k
    simp only [kl,true_and,false_and,
      ite_false,add_zero, mul_mul_mul_comm (signAt _ i) _ (signAt _ i),sign_sq,one_mul]
    by_cases b : j = l
    · subst l
      simp
    rw [ite_eq_right b,mean_sign b]
  by_cases b : i = l
  · subst l
    simp only [a,true_and,false_and,
      ite_false,zero_add, mul_comm (signAt _ k) (signAt _ i),
      mul_mul_mul_comm (signAt _ i) _ (signAt _ i),sign_sq,one_mul]
    by_cases c : j = k
    · subst k
      simp
    rw [ite_eq_right c,mean_sign c]
  simp only [a,b,false_and,ite_false,add_zero]
  apply mean_odd i
  intro u
  rw [sign_flip,sign_stay _ ij,sign_stay _ a,sign_stay _ b,neg_mul,neg_mul]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The Gram matrix of a list of independent sign vectors, scaled by the square root of the list size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {D M : Type} [Fintype M] [Nonempty M] [DecidableEq D]

abbrev Table (M D : Type) := M × D → Bool

def diag (a b : D) : ℝ := if a = b then 1 else 0

def gram (u : Table M D) (a b : D) : ℝ :=
  (∑ j, signAt u (j,a) * signAt u (j,b)) / Fintype.card M

@[simp] theorem diag_self (a : D) : diag a a = 1 := by simp [diag]

omit [DecidableEq D] in
@[simp] theorem gram_self (u : Table M D) (a : D) : gram u a a = 1 := by
  simp [gram]

variable [DecidableEq M] [Fintype D]

theorem mean_gram (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (a b : D) :
    (univ.expect fun u : Table M D => gram u a b) = diag a b := by
  by_cases e : a = b
  · subst b
    simp
  unfold gram
  rw [← expect_div,expect_sum_comm]
  have h (j : M) : (j,a) ≠ (j,b) := by simp [e]
  simp [mean_sign (h _),diag,e]

def cov (M : Type) [Fintype M] [DecidableEq M] (a b c d : D) : ℝ :=
  (univ.expect fun u : Table M D => gram u a b * gram u c d) - diag a b * diag c d

theorem cov_symm (M : Type) [Fintype M] [DecidableEq M] (a b c d : D) :
    cov M a b c d = cov M c d a b := by
  simp only [cov,mul_comm (gram _ a b),mul_comm (diag a b)]

theorem cov_diag (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b c : D) :
    cov M a a b c = 0 := by simp [cov,mean_gram]

theorem cov_off (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {a b c d : D}
    (ab : a ≠ b) (cd : c ≠ d) :
    cov M a b c d = (diag (a,b) (c,d) + diag (a,b) (d,c)) / (Fintype.card M : ℝ) := by
  have h (j k : M) :
      (univ.expect fun u : Table M D =>
        signAt u (j,a)*signAt u (j,b)*(signAt u (k,c)*signAt u (k,d))) =
      if j = k then diag (a,b) (c,d) + diag (a,b) (d,c) else 0 := by
    rw [fourth (by simp [ab]) (by simp [cd])]
    by_cases e : j = k <;> simp [e,diag]
  unfold cov gram
  rw [show diag a b = 0 by simp [diag,ab],zero_mul,sub_zero]
  simp only [div_mul_div_comm,← expect_div,sum_mul,mul_sum,expect_sum_comm,h]
  simp [nsmul_eq_mul]
  field_simp

theorem cov_row (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {a b : D}
    (ab : a ≠ b) (c d : D) :
    cov M a b c d = (diag (a,b) (c,d) + diag (b,a) (c,d)) / (Fintype.card M : ℝ) := by
  by_cases cd : c = d
  · subst c
    rw [cov_symm,cov_diag]
    by_cases e : a = d
    · subst d
      simp [diag,ab.symm]
    simp [diag,e]
  rw [cov_off M ab cd]
  simp only [diag,Prod.mk.injEq,and_comm]

theorem cov_nonneg (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b c d : D) :
    0 ≤ cov M a b c d := by
  by_cases h : a = b
  · subst b
    rw [cov_diag]
  rw [cov_row M h]
  unfold diag
  split_ifs <;> positivity

theorem cov_sum (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b : D) :
    ∑ c, ∑ d, cov M a b c d ≤ 2 / (Fintype.card M : ℝ) := by
  by_cases h : a = b
  · subst b
    simp [cov_diag]
    positivity
  simp only [cov_row M h, ← sum_div, sum_add_distrib, ← Fintype.sum_prod_type (diag (a,b)),
    ← Fintype.sum_prod_type (diag (b,a))]
  simp [diag,one_add_one_eq_two]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Variance of an arbitrary finite linear combination. A nonnegative symmetric kernel is bounded by its maximum row sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {Ω X Y E : Type} [Fintype X] [Fintype Y] [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def quad (K : X → X → ℝ) (v : X → E) :=
  ∑ x, ∑ y, K x y * ⟪v x,v y⟫

def mix (g : X → ℝ) (v : X → E) := ∑ x, g x • v x

theorem mix_sq (g : X → ℝ) (v : X → E) :
    ‖mix g v‖^2 = quad (fun x y => g x*g y) v := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [mix,quad,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [real_inner_comm (v y)]

theorem mix_sub (g h : X → ℝ) (v : X → E) :
    mix g v - mix h v = mix (fun x => g x-h x) v := by
  simp only [mix,sub_smul,sum_sub_distrib]

theorem mix_variance [Nonempty Ω] (g : Ω → X → ℝ) (h : X → ℝ) (v : X → E)
    (mean : ∀ x, (univ.expect fun u => g u x) = h x) :
    (univ.expect fun u => ‖mix (g u) v - mix h v‖^2) =
      quad (fun x y => (univ.expect fun u => g u x*g u y) - h x*h y) v := by
  simp only [mix_sub,mix_sq,quad,expect_sum_comm,← expect_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [sub_mul,mul_sub,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,mean]
  ring

structure KernelBound (K : X → X → ℝ) (b : ℝ) : Prop where
  symm : ∀ x y, K x y = K y x
  pos : ∀ x y, 0 ≤ K x y
  total : ∀ x, ∑ y, K x y ≤ b

theorem KernelBound.control {K : X → X → ℝ} {b : ℝ} (p : KernelBound K b)
    (v : X → E) : quad K v ≤ b * ∑ x, ‖v x‖^2 := by
  let R := fun x y => K x y * ‖v x‖^2
  have one : ∑ x, ∑ y, R x y ≤ b * ∑ x, ‖v x‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold R
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (p.total x) (sq_nonneg _)
  have both : 2*quad K v ≤ ∑ x, ∑ y, (R x y+R y x) := by
    simp only [quad,mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold R
    rw [p.symm y x,← mul_add,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (p.pos x y)
    linarith only [norm_sub_sq_real (v x) (v y),sq_nonneg ‖v x-v y‖]
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun x y => R y x)] at both
  linarith only [one,both]

theorem quad_sum {J : Type} (s : Finset J) (f : J → X → X → ℝ) (v : X → E) :
    quad (fun x y => ∑ i ∈ s, f i x y) v = ∑ i ∈ s, quad (f i) v := by
  simp only [quad,sum_mul]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun x _ => sum_comm

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
