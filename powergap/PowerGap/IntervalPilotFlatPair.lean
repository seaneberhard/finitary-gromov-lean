/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import PowerGap.IntervalPilotRecord
public import PowerGap.PilotPrelude

/-! For each test vector record only its own orbit in the nearly invariant space. The logarithmic cost is linear in the dimension of that space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record_one (a : Fixed s A P.starProjection δ) (dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w) (v : P) (norm : ‖v‖ ≤ 1) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ‖A i v - A j v‖ ≤ ε := by
  let C := fun i => compress P (op (A i)) v
  have b (i : I) : ‖C i‖ ≤ 1 :=
    ((compress P (op (A i))).le_opNorm v).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((compress_le P _).trans (norm_op _))).trans norm)
  have m := unit_family_cost s C (fun i _ => b i) l
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq
  have e : ‖(C i:F) - (C j:F)‖ ≤ ((2:ℝ)^l)⁻¹ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact close_in_cell (by positivity) h i hi j hj eq
  refine (three_distances (A i v) (A j v) (C i:F) (C j:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      linarith only [mul_le_of_le_one_right dp norm,fit])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.fixed_vector (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record_one (fixed z hz) dp fit room v norm
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  exact (k _).trans (h _ (sub hb) _ (sub hi) (same _ hb _ hi))

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The linear cost of recording a single orbit in the upper spectral subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1500000

variable {t i h m : ℕ} {big : 6000001 ≤ t}

theorem scale_floor (big : 6000001 ≤ t) (i : ℕ) :
    (tower t 287370)⁻¹ ≤ (outer big).δ i := by
  let z := tower t 20850
  have p : 1 ≤ z := tower_one _ _
  have tp : 1 ≤ t := by omega
  have cheap := stage_total big
  have e : z^(stageCount t+2) ≤ tower t 287370 := by
    unfold z tower
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ cheap).trans
        ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide))))
  change _ ≤ gap _ z i
  rw [gap,← one_div]
  apply div_le_div₀ (by positivity) _ (by positivity) e
  linarith only [show 1 ≤ z^i from one_le_pow₀ p]

theorem record_cost (big : 6000001 ≤ t) (dim : m ≤ t^91450) :
    (t^287370+3)*m ≤ t^572538 := by
  have tp : 0 < t := by omega
  have a : t^287370+3 ≤ t^287371 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a dim).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem record_fits (big : 6000001 ≤ t) (i h : ℕ) :
    (tower t 287370)⁻¹+2*(blockTrack t i h*tower t 20810) ≤
      blockTrack t i h*tower t 20835 := by
  have a := (scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 20810 ≤ tower t 20835 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 20810 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 20810)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {P : Submodule ℝ F}

theorem Ready.matrix_space (a : Ready big i h s B J K)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (R U) ≤
      blockTrack t i h*tower t 20810)
    (dim : finrank ℝ P ≤ t^91450)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.cells.fixed_vector R T small action
    (fun b hb x hx => fixed _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩))
    (mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos _ _).le)
    (record_fits big i h) (record_cost big dim) v norm

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Real tensors of order two as matrices. The action on the two slots becomes orthogonal conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E) :=
  (TensorProduct.lift (LinearMap.mk₂ ℝ (fun x : E => fun y : F => rankOne ℝ x y)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))).toContinuousLinearMap

theorem mat_pure (x : E) (y : F) : mat (x ⊗ₜ[ℝ] y) = rankOne ℝ x y := by
  unfold mat
  rw [LinearMap.coe_toContinuousLinearMap',TensorProduct.lift.tmul]
  rfl

theorem mat_inner (t : E ⊗[ℝ] F) (x : E) (y : F) : ⟪mat t y,x⟫ = ⟪t,x ⊗ₜ[ℝ] y⟫ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [mat_pure,rankOne_apply,real_inner_smul_left,TensorProduct.inner_tmul,mul_comm]
  | add u v a b => rw [map_add,add_apply,inner_add_left,inner_add_left,a,b]

theorem mat_bound : ‖(mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E))‖ ≤ 1 := by
  apply opNorm_le_bound₂ _ zero_le_one
  intro t y
  by_cases e : mat t y = 0
  · rw [e,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr e)
  rw [← sq,← real_inner_self_eq_norm_sq,mat_inner]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm (𝕜 := ℝ) t (mat t y ⊗ₜ[ℝ] y)).trans_eq ?_
  rw [norm_tmul,one_mul]; ring

set_option maxHeartbeats 500000 in
theorem mat_op (t : E ⊗[ℝ] F) : ‖mat t‖ ≤ ‖t‖ :=
  ((mat (E := E) (F := F)).le_opNorm t).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mat_bound (E := E) (F := F)))

theorem mat_act (U : Rot E) (t : E ⊗[ℝ] E) :
    mat (congrIsometry U U t) = act U (mat t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change mat (U x ⊗ₜ[ℝ] U y) = _
    rw [mat_pure,mat_pure]
    ext z
    change rankOne ℝ (U x) (U y) z = U (rankOne ℝ x y (U.symm z))
    rw [rankOne_apply,rankOne_apply,map_smul,← U.inner_map_map y (U.symm z),
      U.apply_symm_apply]
  | add u v a b => rw [map_add,map_add,map_add,a,b,act,act,act,mul_add,add_mul]

theorem mat_injective :
    Function.Injective (mat : E ⊗[ℝ] F →L[ℝ] (F →L[ℝ] E)) := by
  intro u v h
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x y
  rw [← mat_inner,← mat_inner,h]

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Basis-independent Hilbert–Schmidt identities and the quantitative matrix-space test for the scalar block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {ι : Type} [Fintype ι]

theorem mat_frame (b : OrthonormalBasis ι ℝ F) (D : F →L[ℝ] E) :
    mat (∑ i, D (b i) ⊗ₜ[ℝ] (b i)) = D := by
  ext v
  rw [map_sum,_root_.sum_apply]
  simp only [mat_pure,rankOne_apply]
  conv => rhs; rw [← b.sum_repr' v]
  rw [map_sum]
  simp only [map_smul]

theorem rebuild (b : OrthonormalBasis ι ℝ F) (T : E ⊗[ℝ] F) :
    ∑ i, mat T (b i) ⊗ₜ[ℝ] (b i) = T :=
  mat_injective (mat_frame _ _)

def vec (D : F →L[ℝ] E) :=
  let b := stdOrthonormalBasis ℝ F
  ∑ i, D (b i) ⊗ₜ[ℝ] (b i)

theorem mat_vec (D : F →L[ℝ] E) : mat (vec D) = D :=
  mat_frame _ _

theorem vec_mat (T : E ⊗[ℝ] F) : vec (mat T) = T :=
  rebuild _ _

theorem pair_inner (b : OrthonormalBasis ι ℝ F) (T S : E ⊗[ℝ] F) :
    ⟪T,S⟫ = ∑ i, ⟪mat T (b i),mat S (b i)⟫ := by
  conv => lhs; rw [← rebuild b S]
  simp only [inner_sum,mat_inner]

theorem pair_norm (b : OrthonormalBasis ι ℝ F) (T : E ⊗[ℝ] F) :
    ‖T‖^2 = ∑ i, ‖mat T (b i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,pair_inner b]
  simp only [real_inner_self_eq_norm_sq]

theorem vec_norm (b : OrthonormalBasis ι ℝ F) (D : F →L[ℝ] E) :
    ‖vec D‖^2 = ∑ i, ‖D (b i)‖^2 := by rw [pair_norm b,mat_vec]

theorem vec_bound (D : F →L[ℝ] E) : ‖vec D‖^2 ≤ finrank ℝ F * ‖D‖^2 := by
  let b := stdOrthonormalBasis ℝ F
  rw [vec_norm b]
  have h (i) (_ : i ∈ univ) : ‖D (b i)‖^2 ≤ ‖D‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((D.le_opNorm _).trans_eq (by
      rw [b.orthonormal.norm_eq_one,mul_one])) 2
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum h

set_option exponentiation.threshold 1500000

variable {I : Type} [Finite I] [DecidableEq (Rot E)] {t i h : ℕ} {big : 6000001 ≤ t}
  {s : Finset I} {B : I → Rot E} {J K : E →L[ℝ] E} {P : Submodule ℝ (E ⊗[ℝ] E)}

theorem Ready.pair_space (a : Ready big i h s B J K)
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (congrIsometry U U) ≤
      blockTrack t i h*tower t 20810)
    (dim : finrank ℝ P ≤ t^91450)
    (v : E ⊗[ℝ] E) (mem : v ∈ P) (norm : ‖v‖ ≤ 1) :
    Fits (mat v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.matrix_space (fun U => congrIsometry U U) mat mat_bound mat_act fixed dim ⟨v,mem⟩ norm

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A sharp bound for testing a tensor against a matrix supported on a small space of rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A linear combination of the scalar list has all singular values equal. The statement includes the degenerate lists with one or both units zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Testing a scalar approximation on a harmonic pair. A small first marginal is enough to handle every exceptional range separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A large eigenvalue of a positive operator of trace at most one is witnessed by a unit vector in a small almost invariant spectral subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Quantitative bounds for the two-slot covariance. The pairing error from an exceptional row space is smaller than the chosen spectral threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1500000

variable {t i h k j m d : ℕ} {x β : ℝ}

def threshold (t : ℕ) : ℝ := (↑(t^91450:ℕ):ℝ)⁻¹

theorem threshold_pos (big : 6000001 ≤ t) : 0 < threshold t := by
  have tp : 0 < t := by omega
  unfold threshold
  positivity

theorem threshold_small (big : 6000001 ≤ t) : threshold t ≤ 1 := by
  have tp : 1 ≤ t := by omega
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (one_le_pow₀ tp : 1 ≤ t^91450))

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

theorem pair_rank (big : 6000001 ≤ t) (dim : t^287396 ≤ d) :
    4*(8*t^(splitSize t d)) ≤ d := by
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big dim (by omega)))

theorem pair_tail (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    √(d:ℝ)*(4*(tower t 4)⁻¹) ≤ threshold t/2 := by
  have tp : 1 ≤ t := by omega
  have q : 8*t^300001*t^91450 ≤ t^391452 := by
    rw [mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans_eq (pow_succ' _ _).symm
  have hm : (8:ℝ)*↑(t^300001:ℕ)*↑(t^91450:ℕ) ≤ tower t 4 :=
    le_trans (by exact_mod_cast q) (polynomial_le_tower big (by decide) 4 (by decide))
  have r : √(d:ℝ) ≤ (↑(t^300001:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast dim.trans (le_self_pow₀ (one_le_pow₀ tp) (by decide : 2 ≠ 0))
  have p := tower_pos t 4
  unfold threshold
  field_simp
  linarith only [hm,mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (↑(t^91450:ℕ):ℝ))]

theorem pair_stability (big : 6000001 ≤ t) (dim : d ≤ t^300001) (i h : ℕ) :
    (↑(d*d:ℕ):ℝ)^2 * (((tower t 3)⁻¹)⁻¹*(blockTrack t i h*tower t 20760)) ≤
      blockTrack t i h*tower t 20810 := by
  have e := (block_δ big i).le.trans (block_base big i h)
  let M := tower t 20760
  have m : 0 < M := tower_pos _ _
  have a : (↑(d*d:ℕ):ℝ) ≤ M := by
    have x := Nat.mul_le_mul dim dim
    rw [← pow_add] at x
    exact le_trans (Nat.cast_le.mpr x) (polynomial_le_tower big (by decide) _ (by decide))
  have b : tower t 3 ≤ M := by
    simpa only [pow_one] using
      (tower_raise big (by decide : 3 < 20760) (by omega : 1 ≤ t))
  rw [inv_inv]
  calc
    _ ≤ M^2*(M*(blockTrack t i h*M)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) a 2) (mul_le_mul_of_nonneg_right b
        (mul_nonneg e m.le)) (mul_nonneg (tower_pos _ _).le (mul_nonneg e m.le)) (sq_nonneg _)
    _ = blockTrack t i h * M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) e

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first marginal of a unit tensor is a positive contraction of trace one. The matrix identification is compatible with transposition, contractions and orthogonal changes of basis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Normalize the contracting vector before estimating a large eigenvalue. A bound on the contraction then gives its square for the covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Two-slot reduction of a nearly fixed harmonic tensor. All remaining slots are bundled into an arbitrary real Hilbert space with its own orthogonal action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

end BGT.Gap.Power.Rotations.Interval.Pilot
end
