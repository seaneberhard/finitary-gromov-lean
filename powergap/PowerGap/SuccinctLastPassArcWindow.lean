/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Labels
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctLastPassBalancedAdjoint
public import PowerGap.SuccinctLastPassCoreCluster
public import PowerGap.SuccinctLastPassGramTail
public import PowerGap.SuccinctLastPassKernelBase
public import PowerGap.SuccinctLastPassPartOrbit
public import PowerGap.SuccinctLastPassPhaseCluster
public import PowerGap.SuccinctLastPassPrelude
public import PowerGap.SuccinctLastPassRayScore
public import PowerGap.SuccinctLastPassRotationMean

/-! Combine the phase selection, coarse separation and simultaneous contraction bounds. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

structure ArcControl (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (Rot E)] (C : Finset (Rot E))
    (J K : E →L[ℝ] E) (r : ℕ) (η δ ρ : ℝ) : Prop where
  scalar : ScalarList J K
  access : ∃ (D : Finset (Rot E)) (H m : ℕ) (ε θ : ℝ), CoreAccess D J H m C ∧
    Early D J ε θ ∧ CoreBudget E ε η δ H m r
  scale : 0 ≤ ρ
  small : ρ ≤ 1
  fit : 8*((r+r:ℕ):ℝ) + 2*dR E*(3*η)^2 ≤ dR E*ρ^2
  fraction : 320*(r:ℝ) ≤ dR E

theorem ArcControl.phase (g : ArcControl E C J K r η δ ρ) (c : V ∈ C)
    (high : 1/100 < bias J V) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ NearOn V (scaleMatrix J u) r η := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  exact NearOn.arc g.scalar (p.one z.steps c) b z.powers z.nn z.tiny z.few z.scale z.room high

omit [Nontrivial E] in
theorem ArcControl.nonneg (g : ArcControl E C J K r η δ ρ) : 0 ≤ η := by
  obtain ⟨_,_,_,_,_,_,_,z⟩ := g.access
  exact z.scale

theorem ArcControl.near (g : ArcControl E C J K r η δ ρ)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η)) : separation U V ≤ ρ :=
  a.frame_close (mul_nonneg (by norm_num) g.nonneg) g.scale g.fit

theorem ArcControl.stable (g : ArcControl E C J K r η δ ρ) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖frame (A-1)‖^2 ≤ 1/32 ∧
      ∀ V ∈ C, NearOn V 1 (r+r) (3*η) → ‖(op V-1)*A‖ ≤ δ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  obtain ⟨A,f,a,h⟩ := (p.subset (show B ⊆ C from filter_subset _ _)).stable g.scalar b z w
  refine ⟨A,f,?_,fun V v a => h V (mem_filter.mpr ⟨v,a⟩)⟩
  rw [vec_scale] at a
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  linarith only [a,g.fraction]

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! A degree two comparison for a fixed input and an arbitrary admissible rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

theorem shift_entry (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (nx : ‖x‖ ≤ 1) (nz : ‖z‖ ≤ 1) (v : Admissible Q J K V) :
    |law.mean (fun U => ⟪U⁻¹ x,z⟫^2) - law.mean (fun U => ⟪U⁻¹ (V⁻¹ x),z⟫^2)| ≤
      (tower t 342916)⁻¹ := by
  have fit : Fintype.card (Fin 2) ≤ momentOrder t (finrank ℝ E) := by
    rw [Fintype.card_fin]
    exact (by decide : 2 ≤ 6000001).trans (big.trans
      ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have d := h V v fit (fun _ => z) (fun _ => x) (fun _ => nz) (fun _ => nx)
  have q (U : Rot E) : ⟪(V*U) z,x⟫ = ⟪U⁻¹ (V⁻¹ x),z⟫ := by
    rw [ray_flip_inner,mul_inv_rev,show (U⁻¹ * V⁻¹) x = U⁻¹ (V⁻¹ x) from rfl]
  have m (U : Rot E) : ⟪U z,x⟫ = ⟪U⁻¹ x,z⟫ := ray_flip_inner _ _ _
  unfold testProd at d
  simp only [prod_const,card_univ,Fintype.card_fin,q] at d
  simpa only [m] using d

theorem shift_kernel (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1) (v : Admissible Q J K V) :
    law.mean (fun U => ‖B (U⁻¹ (V⁻¹ x))‖^2) - law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      dR E * (tower t 342916)⁻¹ := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [ray_square_sum b B]
  rw [expect_sum,expect_sum,← sum_sub_distrib]
  have nz (i) : ‖adjoint B (b i)‖ ≤ 1 := by
    refine ((adjoint B).le_opNorm _).trans ?_
    rw [adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one]
    exact nb
  refine (sum_le_sum (fun i _ => le_trans (le_abs_self _)
    ((abs_sub_comm _ _).le.trans (shift_entry big h nx (nz i) v)))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! Extract the component on the good subspace by applying one field-line reflection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

theorem kernel_flip (s : ScalarList J K) (p : P = forbidden J K Q) (x : E) :
    ∃ V : Rot E, Admissible Q J K V ∧ x - V⁻¹ x = (2:ℝ) • Pᗮ.starProjection x := by
  subst P
  let P := forbidden J K Q
  let z := Pᗮ.starProjection x
  have h : z ∈ Pᗮ := Pᗮ.starProjection_apply_mem _
  let V := negateOn (fieldLine J K z)
  have o := CutGram.full_line s h
  have a : V (P.starProjection x) = P.starProjection x :=
    negateOn_fix (perp_symmetry o (P.starProjection_apply_mem _))
  have b : V z = -z := negateOn_flip (fieldLine_self _ _ _)
  refine ⟨V,field_sign s (field_free s h),?_⟩
  have v : x = P.starProjection x + z :=
    (starProjection_add_starProjection_orthogonal (K := P) x).symm
  rw [show V⁻¹ = V from negateOn_inv _]
  change x - V x = (2:ℝ) • z
  calc
    x - V x = (P.starProjection x + z) - V (P.starProjection x + z) := congrArg (fun y => y - V y) v
    _ = _ := by rw [map_add,a,b,two_smul];abel

omit [FiniteDimensional ℝ E] in
theorem kernel_diff (law : Law E) (A : E →L[ℝ] E) {u v w : E}
    (p : u-v = (2:ℝ) • w) :
    2*law.mean (fun U => ‖A (U⁻¹ w)‖^2) ≤
      law.mean (fun U => ‖A (U⁻¹ u)‖^2) + law.mean (fun U => ‖A (U⁻¹ v)‖^2) := by
  rw [← Law.mean_add,← expect_scale]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (law.pos _ hi)
  have q := norm_sub_le (A (i.2⁻¹ u)) (A (i.2⁻¹ v))
  rw [← map_sub,← map_sub,p,map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num)] at q
  linarith only [pow_le_pow_left₀ (by positivity) q 2,
    sq_nonneg (‖A (i.2⁻¹ u)‖-‖A (i.2⁻¹ v)‖)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! A near-identity contraction absorbs at most a fixed part of the mean square on the good subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

omit [FiniteDimensional ℝ E] in
theorem unit_half_change (f : ‖A‖ ≤ 1) : ‖(1/2:ℝ) • (1-A)‖ ≤ 1 := by
  have e : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x => by simp)
  have h := (norm_sub_le (1 : E →L[ℝ] E) A).trans (add_le_add e f)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [h]

theorem frame_half_change (A : E →L[ℝ] E) :
    ‖frame ((1/2:ℝ) • (1-A))‖^2 = ‖frame (A-1)‖^2/4 := by
  rw [frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_of_nonneg (by norm_num),
    mul_pow,frame_sub,frame_sub,norm_sub_rev]
  ring

variable [Nontrivial E]
theorem kernel_loss (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 342916)⁻¹ ≤ 1/32) (hx : x ∈ (forbidden J K Q)ᗮ) :
    ‖x‖^2 ≤ 4 * law.mean (fun U => ‖A (U⁻¹ x)‖^2) := by
  let B := (1/2:ℝ) • (1-A)
  have b : 2*‖frame B‖^2 + dR E*(tower t 342916)⁻¹ ≤ 1/16 := by
    unfold B
    rw [frame_half_change]
    linarith only [cost,fee]
  have q := (ray_input big h s dim (unit_half_change f) hx).trans
    (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  have u (U : Rot E) : ‖x‖^2 ≤ 2*‖A (U⁻¹ x)‖^2 + 8*‖B (U⁻¹ x)‖^2 := by
    let z := U⁻¹ x
    have v : A z + (2:ℝ) • B z = z := by
      simp only [B,smul_apply,sub_apply,smul_smul]
      norm_num
    have k := norm_add_le (A z) ((2:ℝ) • B z)
    rw [v,norm_smul,Real.norm_of_nonneg (by norm_num),show ‖z‖ = ‖x‖ from U⁻¹.norm_map _] at k
    change _ ≤ 2*‖A z‖^2 + 8*‖B z‖^2
    linarith only [pow_le_pow_left₀ (norm_nonneg _) k 2,sq_nonneg (‖A z‖-2*‖B z‖)]
  have v : law.mean (fun _ => ‖x‖^2) ≤
      law.mean (fun U => 2*‖A (U⁻¹ x)‖^2 + 8*‖B (U⁻¹ x)‖^2) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (u _) (law.pos _ hi)
  rw [Law.mean_const,Law.mean_add,expect_scale,expect_scale] at v
  unfold B at v
  linarith only [q,v]

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! A map small on the translated range of a common contraction is small on every good direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

variable [Nontrivial E]

theorem kernel_action (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 342916)⁻¹ ≤ 1/32)
    (unit : ‖x‖ ≤ 1) (hit : ∀ i ∈ law.atoms, ‖adjoint A (i.2⁻¹ x)‖ ≤ δ) :
    ‖Pᗮ.starProjection x‖^2 ≤ 4*(δ^2 + dR E*(tower t 342916)⁻¹) := by
  have g : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map _).le.trans f
  have a : ‖frame (adjoint A-1)‖^2 ≤ 1/32 := by
    rw [← adjoint_one (𝕜 := ℝ) (E := E),← map_sub,ray_frame_adjoint]
    exact cost
  obtain ⟨V,v,q⟩ := kernel_flip s p x
  have d := kernel_loss big h s dim g a fee
    (show Pᗮ.starProjection x ∈ (forbidden J K Q)ᗮ by rw [← p];exact Pᗮ.starProjection_apply_mem _)
  have u : law.mean (fun U => ‖adjoint A (U⁻¹ x)‖^2) ≤ δ^2 := by
    refine le_trans ?_ (law.mean_const _).le
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hit i hi) 2) (law.pos _ hi)
  have w := shift_kernel big h unit g v
  have z := kernel_diff law (adjoint A) q
  linarith only [d,u,w,z,mul_nonneg (dR_nonneg E) (inv_nonneg.mpr (tower_pos t 342916).le)]

theorem kernel_restrict (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 342916)⁻¹ ≤ 1/32)
    (u : ‖M‖ ≤ 2) (hit : ∀ i ∈ law.atoms, ‖M*op i.2*A‖ ≤ δ)
    (c : 0 ≤ ε) (r : 16*(δ^2 + dR E*(tower t 342916)⁻¹) ≤ ε^2) :
    ‖M*Pᗮ.starProjection‖ ≤ ε := by
  rw [← adjoint.norm_map (M*Pᗮ.starProjection),transpose_mul,proj_adj]
  refine opNorm_le_of_unit_norm c (fun x nx => ?_)
  let y := (1/2:ℝ) • x
  have ny : ‖y‖ = 1/2 := by rw [show y=(1/2:ℝ) • x from rfl,norm_smul,nx,mul_one,
    Real.norm_of_nonneg (by norm_num)]
  have a : ‖adjoint M y‖ ≤ 1 := by
    refine ((adjoint M).le_opNorm _).trans ?_
    rw [adjoint.norm_map,ny]
    linarith only [u]
  have v (i) (hi : i ∈ law.atoms) : ‖adjoint A (i.2⁻¹ (adjoint M y))‖ ≤ δ := by
    have d := (adjoint (M*op i.2*A)).le_opNorm y
    rw [adjoint.norm_map,transpose_mul,transpose_mul,adj_op_inv] at d
    exact d.trans ((mul_le_of_le_one_right (norm_nonneg _) (by rw [ny];norm_num)).trans (hit i hi))
  have w := kernel_action big h s p dim f cost fee a v
  unfold y at w
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow] at w
  apply le_of_sq_le_sq _ c
  change ‖Pᗮ.starProjection (adjoint M x)‖^2 ≤ _
  linarith only [w,r]

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! A uniform restriction estimate after any permitted right translate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

omit [FiniteDimensional ℝ E] in
theorem kernel_twist (U V X W : Rot E) (A : E →L[ℝ] E) :
    (op V-op U)*op X*op W*A =
      op (U*(X*W)) * ((op ((X*W)⁻¹*(U⁻¹*V)*(X*W))-1)*A) := by
  have e : U*(X*W)*((X*W)⁻¹*(U⁻¹*V)*(X*W)) = V*(X*W) := by group
  rw [← mul_assoc (op (U*(X*W))),mul_sub,mul_one,← map_mul op,e]
  rw [sub_mul,sub_mul,← map_mul op,← map_mul op,← map_mul op,← map_mul op]
  simp only [mul_assoc]

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

theorem ArcControl.uniform (g : ArcControl E C J K r η δ ρ)
    (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (p : P = forbidden J K Q) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (fee : dR E*(tower t 342916)⁻¹ ≤ 1/32)
    (near : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (inside : ∀ i ∈ law.atoms, (X*i.2)⁻¹*(U⁻¹*V)*(X*i.2) ∈ C)
    (c : 0 ≤ ε) (a : 16*(δ^2 + dR E*(tower t 342916)⁻¹) ≤ ε^2) :
    ‖(op V-op U)*op X*Pᗮ.starProjection‖ ≤ ε := by
  obtain ⟨A,f,cost,small⟩ := g.stable
  refine kernel_restrict big h g.scalar p dim f cost fee ?_ ?_ c a
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans ?_)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op V) (norm_op U)).trans_eq (by norm_num))
  intro i hi
  rw [kernel_twist]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans
    (small _ (inside i hi) (near.pull _)))

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! The exceptional rank pays for the normalized error from any aligned pair, including all its controlled powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

theorem arc_fee (big : 6000001 ≤ t) (lo : t^e ≤ d) (fit : ((Rotations.Succinct.LastPass.splitAt e)+25)+j+j < e) :
    320*(↑(t^((Rotations.Succinct.LastPass.splitAt e)+25):ℕ):ℝ) ≤ (d:ℝ)*(invPower t j)^2 := by
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,le_div_iff₀ (power_pos big _)]
  change 320*power t ((Rotations.Succinct.LastPass.splitAt e)+25) * power t (j+j) ≤ (d:ℝ)
  rw [mul_assoc,power_mul]
  exact (power_gain big (by omega : ((Rotations.Succinct.LastPass.splitAt e)+25)+(j+j) < e) (by norm_num)).trans
    (Nat.cast_le.mpr lo)

theorem arc_fit (big : 6000001 ≤ t) (hi : d ≤ t^900001) (lo : t^e ≤ d)
    (fit : ((Rotations.Succinct.LastPass.splitAt e)+25)+j+j < e) :
    8*(((t^((Rotations.Succinct.LastPass.splitAt e)+25)+t^((Rotations.Succinct.LastPass.splitAt e)+25):ℕ)):ℝ) + 2*(d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤
      (d:ℝ)*(invPower t j)^2 := by
  have a : (d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤ 1 := by
    refine le_trans ?_ (core_walk big hi)
    have w : 1 ≤ (coreM t:ℝ) := by rw [coreM_cast];exact tower_one _ _
    have v := tower_pos t 50
    gcongr
    linarith only [w]
  rw [Nat.cast_add]
  have l : 1 ≤ (↑(t^((Rotations.Succinct.LastPass.splitAt e)+25):ℕ):ℝ) := power_one big _
  linarith only [a,arc_fee big lo fit,l]

variable [DecidableEq (Rot E)]

theorem ArcScale.control (big : 6000001 ≤ t) (g : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (a : CoreAccess D J (coreH t) (coreM t) C)
    (b : Early D J (arcThreshold t e) θ) (fit : ((Rotations.Succinct.LastPass.splitAt e)+25)+j+j < e) :
    ArcControl E C J K (t^((Rotations.Succinct.LastPass.splitAt e)+25)) (tower t 50)⁻¹ (tower t 40)⁻¹ (invPower t j) :=
  ⟨s,⟨D,_,_,_,_,a,b,common_budget big g⟩,(invPower_pos big j).le,invPower_one big _,
    arc_fit big g.max g.lower fit,
    (arc_fee big g.lower fit).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (invPower_pos big _).le (invPower_one big _)))⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! Quantitative budget at the translated inputs that occur in the conditioning argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

theorem arc_design_small (big : 6000001 ≤ t) (hi : d ≤ t^900001) :
    (d:ℝ) * (tower t 342916)⁻¹ ≤ invPower t 2000000 := by
  rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
  have q : (d:ℝ) ≤ power t 900001 := Nat.cast_le.mpr hi
  refine (mul_le_mul_of_nonneg_right q (power_pos big _).le).trans ?_
  rw [power_mul]
  exact polynomial_le_tower big (by decide) _ (by decide)

theorem arc_precision (big : 6000001 ≤ t) (hi : d ≤ t^900001) :
    (d:ℝ)*(tower t 342916)⁻¹ ≤ 1/32 ∧
      16*(((tower t 40)⁻¹)^2 + (d:ℝ)*(tower t 342916)⁻¹) ≤ (invPower t 816545)^2 := by
  have h := arc_design_small big hi
  have p : ((tower t 40)⁻¹)^2 ≤ invPower t 2000000 := by
    rw [inv_pow,invPower]
    exact (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (power_pos big _)).mpr
      ((polynomial_le_tower big (by decide) _ (by decide)).trans
        (le_self_pow₀ (tower_one _ _) (by decide)))
  refine ⟨h.trans ((invPower_tiny big (by decide)).trans (by norm_num)),?_⟩
  rw [sq (invPower t 816545),invPower_mul]
  linarith only [h,p,invPower_gain big (by decide : 816545+816545 < 2000000)
    (by norm_num : (32:ℝ) ≤ 6000001)]

theorem arc_price (big : 6000001 ≤ t) (lo : 54 ≤ j) {d : ℕ} (dp : 0 < d) :
    (t^50+3)*2 ≤ d*t^(j-1) := by
  have tp : 0 < t := by omega
  have b := Nat.mul_le_mul_right (t^50) (show 8 ≤ t by omega)
  have h := pow_pos tp 50
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ dp)
  exact le_trans (by omega : (t^50+3)*2 ≤ t*t^50) ((pow_succ' _ _).symm.le.trans
    (Nat.pow_le_pow_right tp (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! A phase label per point, with a common estimate on equal-label pairs in the same coarse cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


theorem ArcControl.labels [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i)) :
    ∃ f : I → ℕ, (S.image f).card ≤ 2^((l+3)*2) ∧ ∀ i ∈ S, ∀ j ∈ S, f i = f j →
      NearOn ((R i)⁻¹ * R j) 1 (r+r) (3*((2:ℝ)^l)⁻¹) := by
  have e (i : I) : ∃ z : ℂ, i ∈ S → ‖z‖ = 1 ∧
      NearOn (R i) (scaleMatrix J z) r ((2:ℝ)^l)⁻¹ := by
    by_cases hi : i ∈ S
    · obtain ⟨u,s,c⟩ := g.phase (a i hi) (w i hi)
      exact ⟨u,fun _ => ⟨s,c⟩⟩
    exact ⟨0,fun p => (hi p).elim⟩
  choose z h using e
  have b := unit_family_cost S z (fun i hi => (h i hi).1.le) l
  rw [Complex.finrank_real_complex] at b
  obtain ⟨f,num,col⟩ := realization S z ((2:ℝ)^l)⁻¹
  refine ⟨f,num.trans b,fun i hi j hj hj' => ?_⟩
  exact (h i hi).2.translate (h j hj).2 g.scalar (close_in_cell g.nonneg col i hi j hj hj')

theorem ArcControl.clique [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ < separation (R i) (R j)) :
    S.card ≤ 2^((l+3)*2) := by
  obtain ⟨f,b,h⟩ := g.labels a w
  have inj : Set.InjOn f S := fun i hi j hj e =>
    Classical.byContradiction fun v => (sep i hi j hj v).not_ge (g.near (h i hi j hj e))
  rwa [card_image_of_injOn inj] at b

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! One representative per cluster of scalar multiples at the coarse scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

variable {a₀ b₀ c₀ : Finset (Rot E)}

structure Mesh (J : E →L[ℝ] E) (A B : Finset (Rot E)) : Prop where
  subset : B ⊆ A
  low : ∀ U ∈ B, ∀ V ∈ B, U ≠ V → bias J (U⁻¹*V) < 1/50
  covers : ∀ U ∈ A, ∃ V ∈ B, 1/50 ≤ bias J (V⁻¹*U)

variable [Nontrivial E]

theorem mesh_exists (s : ScalarList J K) (a₀ : Finset (Rot E)) :
    ∃ b₀, Mesh J a₀ b₀ := by
  have sym (U V : Rot E) : bias J (U⁻¹*V) = bias J (V⁻¹*U) := by
    rw [← bias_reverse s,mul_inv_rev,inv_inv]
  have refl (U : Rot E) (_ : U ∈ a₀) : 1/50 ≤ bias J (U⁻¹*U) := by
    simp only [inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  obtain ⟨a,u,w,f⟩ := score_net a₀ (fun U V => bias J (U⁻¹*V)) _ sym refl
  exact ⟨a,u,w,f⟩

omit [Nontrivial E] in
theorem Mesh.nonempty (p : Mesh J a₀ b₀) (h : a₀.Nonempty) : b₀.Nonempty := by
  obtain ⟨x,w⟩ := h
  obtain ⟨y,v,_⟩ := p.covers x w
  exact ⟨y,v⟩

theorem Mesh.apart (p : Mesh J a₀ b₀) : Apart b₀ 1 := by
  intro U u V v n
  by_contra! d
  have k := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at k
  linarith only [k,real_le_bias J (U⁻¹*V),p.low U u V v n]

omit [Nontrivial E] in
theorem Mesh.assign (p : Mesh J a₀ b₀) :
    ∃ f : Rot E → Rot E, ∀ U ∈ a₀, f U ∈ b₀ ∧ 1/100 < bias J ((f U)⁻¹*U) := by
  have w (U : Rot E) : ∃ V, U ∈ a₀ → V ∈ b₀ ∧ 1/100 < bias J (V⁻¹*U) := by
    by_cases u : U ∈ a₀
    · obtain ⟨V,v,g⟩ := p.covers U u
      exact ⟨V,fun _ => ⟨v,(by norm_num : (1:ℝ)/100 < 1/50).trans_le g⟩⟩
    exact ⟨U,fun k => (u k).elim⟩
  exact Classical.axiomOfChoice w

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! Choosing one point of a finite set per occurring pair of labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

variable {L : Type} [DecidableEq L]

theorem label_reps {I : Type} [DecidableEq I] [Nonempty I]
    {s : Finset I} (f : I → L) :
    ∃ c ⊆ s, c.card ≤ (s.image f).card ∧ ∀ x ∈ s, ∃ y ∈ c, f y = f x := by
  have u (z : L) : ∃ y : I, z ∈ s.image f → y ∈ s ∧ f y = z := by
    by_cases p : z ∈ s.image f
    · obtain ⟨y,v,h⟩ := mem_image.mp p
      exact ⟨y,fun _ => ⟨v,h⟩⟩
    exact ⟨Classical.arbitrary I,fun w => (p w).elim⟩
  choose g a using u
  refine ⟨(s.image f).image g,?_,card_image_le,fun x hx => ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (a z hz).1
  have e := mem_image_of_mem f hx
  exact ⟨g (f x),mem_image_of_mem g e,(a (f x) e).2⟩

theorem paired_reps {T : Type} [DecidableEq T]
    {s : Finset T} {a₀ : Finset L} (f : T → L) (g : s → ℕ)
    (u : ∀ i ∈ s, f i ∈ a₀) (v : (univ.image g).card ≤ n) :
    ∃ c ⊆ s, c.card ≤ n*a₀.card ∧
      ∀ x : s, ∃ y : s, y.val ∈ c ∧ f y.val = f x.val ∧ g y = g x := by
  by_cases h : Nonempty s
  · let k := fun x : s => (g x,f x.val)
    obtain ⟨b,_,z,j⟩ := label_reps (s := univ) k
    have t : univ.image k ⊆ (univ.image g) ×ˢ a₀ := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image_of_mem g hx,u x.val x.property⟩
    have r := (card_le_card t).trans ((card_product _ _).le.trans (Nat.mul_le_mul_right _ v))
    refine ⟨b.image Subtype.val,?_,card_image_le.trans (z.trans r),fun x => ?_⟩
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property
    obtain ⟨y,hy,p⟩ := j x (mem_univ _)
    exact ⟨y,mem_image_of_mem _ hy,congrArg Prod.snd p,congrArg Prod.fst p⟩
  exact ⟨∅,empty_subset _,by simp,fun x => (h ⟨x⟩).elim⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! Record just one scalar phase per long word, and thin the short family without any phase cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 1200000

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


theorem Mesh.refine (p : Mesh J a₀ b₀) (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (c : ∀ U ∈ a₀, ∀ V ∈ a₀, U⁻¹*V ∈ C) :
    ∃ c₀ ⊆ a₀, c₀.card ≤ 2^((l+3)*2)*b₀.card ∧
      ∀ X ∈ a₀, ∃ Y ∈ c₀, NearOn (Y⁻¹*X) 1 (r+r) (3*((2:ℝ)^l)⁻¹) := by
  obtain ⟨f,w⟩ := p.assign
  let B := fun X : a₀ => (f X.val)⁻¹*X.val
  have h (X : a₀) (_ : X ∈ univ) : B X ∈ C :=
    c _ (p.subset (w X X.property).1) _ X.property
  obtain ⟨u,cost,k⟩ := g.labels h (fun X _ => (w X X.property).2)
  obtain ⟨a,v,b,t⟩ := paired_reps f u (fun X hx => (w X hx).1) cost
  refine ⟨a,v,b,fun X hx => ?_⟩
  obtain ⟨Y,y,b',e⟩ := t ⟨X,hx⟩
  have l := k Y (mem_univ _) ⟨X,hx⟩ (mem_univ _) e
  unfold B at l
  simp only [b',mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at l
  exact ⟨Y,y,l⟩

omit [Nontrivial E] in
theorem Mesh.thin (p : Mesh J a₀ b₀) (g : ArcControl E C J K r η δ ρ)
    (c : ∀ U ∈ b₀, ∀ V ∈ b₀, U⁻¹*V ∈ C) :
    ThinFamily b₀ id J := by
  obtain ⟨_,_,_,_,_,u,b,z⟩ := g.access
  intro X hx Y hy v
  exact b.small ((u.one z.steps (c X hx Y hy)).mem (by decide) z.powers) z.nn z.tiny
    (p.low X hx Y hy v)

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! Round at the small scale on every translate of a good column. On the whole space only a coarse estimate is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

def ArcRound (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (X Y : Rot E) :=
  separation X Y ≤ invPower t 200 ∧
    ∀ V ∈ D^(3*L), ‖(op X - op Y)*op V*Pᗮ.starProjection‖ ≤ invPower t 816545

def ArcNet (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (c₀ : Finset (Rot E)) :=
  ∀ X ∈ D^(32*L), ∃ Y ∈ c₀, ArcRound D t L P X Y

theorem Design.arc_net (p : Ready big i h S R J K) (a : Design law Q q t i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (m : Mesh J ((relatives S R)^(32*orbitLength t q j)) b₀) :
    ∃ c₀, ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c₀ ∧
      c₀.card ≤ 2^((t^50+3)*2)*b₀.card := by
  let := Ready.nontrivial p
  have lo := g.lo
  have u := g.control big p.units (Ready.arc_access p q room) b (j := 200) (by unfold Rotations.Succinct.LastPass.splitAt; split <;> omega)
  have one := Ready.has_one p
  have sym := relatives_inv S R
  obtain ⟨c,hc,z,h⟩ := m.refine u (fun _ x _ y => arc_diff big one sym le_rfl x y)
  refine ⟨c,fun X hx => ?_,z⟩
  obtain ⟨Y,hy,w⟩ := h X hx
  refine ⟨Y,hy,by rw [separation_symm];exact u.near w,fun V hv => ?_⟩
  have f := arc_precision big p.dim
  refine u.uniform big a.moments rfl (ray_capacity p a) f.1 w ?_
    (invPower_pos big _).le f.2
  intro i hi
  have l := mul_mem_mul hv (atom_word p a hi)
  rw [← pow_add] at l
  refine arc_twist big one sym (hc hy) hx l le_rfl ?_
  have t₀ : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have d : 5 ≤ t^900002 := le_trans (by omega : 5 ≤ t) (Nat.le_self_pow (by decide) _)
  exact le_trans (by omega : _ ≤ orbitLength t q j * 5) (Nat.mul_le_mul_left _ d)

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end

/-! Telescope the number of coarse phase classes. Only one phase record is charged at the longer length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.LastPass
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 2500000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

theorem Design.arc_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 1978228 ≤ e+k+m)
    (low : 54 ≤ k) (z : ℕ) (room : z+t^m ≤ t^342850)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  let := Ready.nontrivial p
  choose f hf using fun j => mesh_exists p.units ((relatives S R)^orbitLength t q j)
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have cost : (f (z+t^m)).card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
    rcases min_le_iff.mp fee with small|large
    · have w := price_upper (univ : Finset (f (z+t^m))) (fun U => U.val)
        (by norm_num : (1:ℝ)/10000 ≤ 1)
      have a : (univ : Finset (f (z+t^m))).card ≤ 2^(16*(finrank ℝ E)^2) := by
        refine le_trans ?_ w
        apply card_le_cost
        intro U _ V _ ne
        exact ((hf _).apart _ U.property _ V.property (fun z => ne (Subtype.ext z))).trans_le
          (separation_le _ _)
      rw [card_univ,Fintype.card_coe] at a
      refine a.trans (Nat.pow_le_pow_right (by decide) ?_)
      rw [sq,Nat.mul_left_comm, Nat.mul_assoc (finrank ℝ E),← pow_add]
      apply Nat.mul_le_mul_left
      refine (Nat.mul_le_mul (show 16 ≤ t by omega) scale.upto).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h : t^1978227 ≤ finrank ℝ E*t^(k-1)*t^m := by
      refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale.lower))
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) h)
    refine p.cap _ (orbit_limit big d.length room) _ (hf _).subset ?_
    intro U x V y uv
    exact ((fixed_margin big p.index p.stage d.error room).trans
      (show fixedR t ≤ 1 from dyadic_small _ _)).trans_lt
      (((hf _).apart U x V y uv).trans_le (separation_le U V))
  obtain ⟨v,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^m) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  rw [← add_assoc] at c
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have b' : Mesh J ((relatives S R)^(32*orbitLength t q (z+v))) (f (z+v+1)) :=
    by rw [← orbit_succ]; exact hf _
  obtain ⟨a,w,hc⟩ := d.arc_net p g (by omega : z+v ≤ z+t^m) b b'
  refine ⟨z+v,by omega,by omega,f (z+v),a,hf _,w,?_⟩
  refine hc.trans ((Nat.mul_le_mul_left _ c).trans ?_)
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have r := arc_price big low (finrank_pos (R := ℝ) (M := E))
  refine (Nat.add_le_add_right r _).trans ?_
  rw [← two_mul,← mul_left_comm (finrank ℝ E)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 2 ≤ t by omega))).trans
    (by rw [← pow_succ',Nat.sub_add_cancel (by omega)])

end Sketch
end BGT.Gap.Power.Rotations.Succinct.LastPass
end
