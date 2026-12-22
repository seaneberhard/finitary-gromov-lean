/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotTraceCost
public import PowerGap.Means
public import PowerGap.PilotPrelude

/-! A spectral cut of the observed covariance gives a common exceptional space. Only that space needs a square record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap Submodule

set_option exponentiation.threshold 1200000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E}
  {I A M : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype M]

theorem sample_symm (u : I → Table M A) (v : (I → A) → E) :
    (mat (sampled u v)).toLinearMap.IsSymmetric := by
  have w (x y : I → A) : weight u (x,y) = weight u (y,x) := by
    unfold weight gram
    exact prod_congr rfl fun i _ => by simp only [mul_comm]
  intro x y
  change ⟪mat (sampled u v) x,y⟫ = ⟪x,mat (sampled u v) y⟫
  rw [real_inner_comm _ x,mat_inner,mat_inner]
  simp only [sampled,mix,Fintype.sum_prod_type,sum_inner,real_inner_smul_left,pairs,inner_tmul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [w,mul_comm ⟪v k,y⟫]

theorem defect_symm (u : I → Table M A) (v : (I → A) → E) :
    (defect (sampled u v)).toLinearMap.IsSymmetric := by
  intro x y
  have q : ⟪mat (sampled u v) x,y⟫ = ⟪x,mat (sampled u v) y⟫ := sample_symm u v x y
  change ⟪x-(finrank ℝ E : ℝ) • mat (sampled u v) x,y⟫ =
    ⟪x,y-(finrank ℝ E : ℝ) • mat (sampled u v) y⟫
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,q]

theorem discarded (big : 6000001 ≤ t) (symm : D.toLinearMap.IsSymmetric)
    (small : ‖vec D‖^2 * power t 516 ≤ (finrank ℝ E : ℝ)) :
    ∃ P : Submodule ℝ E, finrank ℝ P * t^488 ≤ finrank ℝ E ∧
      ‖D*Pᗮ.starProjection‖ ≤ 1/100000 := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  let s : Finset (Fin (finrank ℝ E)) := {i | 1/100000 < |a i|}
  have lim : (s.card:ℝ)*(1/100000:ℝ)^2 ≤ ‖vec D‖^2 := by
    rw [vec_norm b]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => sq_nonneg ‖D (b i)‖))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [d.eval,norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one]
    exact pow_le_pow_left₀ (by norm_num) ((mem_filter.mp hi).2.le) _
  refine ⟨axis b s,?_,?_⟩
  · have m : power t 488 * (100000:ℝ)^2 ≤ power t 516 := by
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num)
        ((by norm_num : (100000:ℝ) ≤ 6000001).trans (power_big big 1 le_rfl)) 2))
        (power_pos big _).le).trans ?_
      rw [sq,power_mul,power_mul]
      exact power_mono big (by decide)
    rw [axis_rank]
    have z : (s.card:ℝ) * power t 488 ≤ (finrank ℝ E:ℝ) := by
      refine le_trans ?_ small
      linarith only [mul_le_mul_of_nonneg_right lim (power_pos big 516).le,
        mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) s.card)]
    unfold power at z
    exact_mod_cast z
  have k := d.residual s 0 (show (0:ℝ) ≤ 1/100000 by norm_num)
    (fun i h => by simpa [s] using h)
  rw [zero_smul,sub_zero] at k
  rwa [← adjoint.norm_map,transpose_mul,proj_adj,d.adj]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Recover operator closeness on the full space from the sample and a record on the discarded subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1500000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem columns_projected
    (recorded : ‖columns P V-columns P W‖ ≤ δ) :
    ‖(op V-op W)*P.starProjection‖ ≤ δ := by
  have eq : (op V-op W)*P.starProjection =
      (columns P V-columns P W).comp P.orthogonalProjectionOnto := rfl
  rw [eq]
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    P.orthogonalProjectionOnto_norm_le).trans recorded)

theorem moved_scaled (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (near : ‖D*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖D*((finrank ℝ E:ℝ) • mat Y)‖ ≤ 1/10000 := by
  rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left near (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  have h := projected_dim big dim 3 (by decide)
  have b : (10000:ℝ) ≤ tower t 3 := le_trans (by norm_num) (tower_big big 3 (by decide))
  exact (mul_le_mul h b (by norm_num) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem recovered (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (recorded : ‖columns P V-columns P W‖ ≤ ((2:ℝ)^18)⁻¹)
    (near : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖op V-op W‖ ≤ (weak big).ρ 0 := by
  let D := op V-op W
  let A := (finrank ℝ E:ℝ) • mat Y
  have eq : D = D*P.starProjection + D*A*Pᗮ.starProjection +
      D*(defect Y*Pᗮ.starProjection) := by
    change D = _ + D*((1-A)*Pᗮ.starProjection)
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal]
    have ring_id (X Z T : E →L[ℝ] E) :
        X = X*Z + X*T*(1-Z) + X*((1-T)*(1-Z)) := by
      rw [← mul_assoc,mul_sub X 1 T,mul_one,sub_mul,mul_sub X 1 Z,mul_one]
      abel
    exact ring_id _ _ _
  have e₁ : ‖D*P.starProjection‖ ≤ ((2:ℝ)^18)⁻¹ := columns_projected recorded
  have e₂ : ‖D*A*Pᗮ.starProjection‖ ≤ 1/10000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      Pᗮ.starProjection_norm_le).trans (moved_scaled big dim near))
  have a : ‖D‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have e₃ : ‖D*(defect Y*Pᗮ.starProjection)‖ ≤ 2*(1/100000) :=
    (norm_mul_le _ _).trans (mul_le_mul a cut (norm_nonneg _) (by norm_num))
  change ‖D‖ ≤ widthAt (t^300000) 3 0
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add e₁ e₂)) e₃).trans ?_)
  norm_num [widthAt]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control the two off-diagonal blocks of a relative letter by the same observation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 1500000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem moved_refined (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (near : ‖D*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖D*((finrank ℝ E:ℝ) • mat Y)‖ ≤ 1/100000 := by
  rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left near (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  have h := projected_dim big dim 3 (by decide)
  have b : (100000:ℝ) ≤ tower t 3 := by
    have aux : 100000 ≤ t^300001 := (show 100000 ≤ t by omega).trans
      (Nat.le_self_pow (by decide) t)
    simpa using projected_dim big aux 3 (by decide)
  exact (mul_le_mul h b (by norm_num) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem seen_complement (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (near : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 3/100000 := by
  let D := op V-op W
  let A := (finrank ℝ E:ℝ) • mat Y
  have eq : D*Pᗮ.starProjection = D*A*Pᗮ.starProjection +
      D*(defect Y*Pᗮ.starProjection) := by
    change D*Pᗮ.starProjection = _ + D*((1-A)*Pᗮ.starProjection)
    rw [← mul_assoc D (1-A),mul_sub D 1 A,mul_one,sub_mul D (D*A),add_sub_cancel]
  have c : ‖D*A*Pᗮ.starProjection‖ ≤ 1/100000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      Pᗮ.starProjection_norm_le).trans (moved_refined big dim near))
  have a : ‖D‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have f : ‖D*(defect Y*Pᗮ.starProjection)‖ ≤ 2*(1/100000) :=
    (norm_mul_le _ _).trans (mul_le_mul a cut (norm_nonneg _) (by norm_num))
  change ‖D*Pᗮ.starProjection‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add c f).trans_eq (by norm_num))

theorem two_sides (V : Rot E) (P : Submodule ℝ E) :
    ‖P.starProjection*(op V-1)‖ = ‖(op V-1)*P.starProjection‖ := by
  rw [← adjoint.norm_map (P.starProjection*(op V-1)),transpose_mul,proj_adj,
    map_sub,counit,adjoint_one]
  change ‖(op V⁻¹-1)*P.starProjection‖ = _
  rw [← op_left V ((op V⁻¹-1)*P.starProjection),
    ← mul_assoc,mul_sub,← map_mul,mul_inv_cancel,map_one,mul_one,← neg_sub (op V),neg_mul,norm_neg]

theorem anchored_motion {A : Rot E}
    (b : ‖(op V-op A)*P.starProjection‖ ≤ δ) :
    ‖P.starProjection*(op (A⁻¹*V)-1)‖ ≤ δ := by
  rw [two_sides,← op_left A,← mul_assoc,mul_sub,← map_mul,mul_inv_cancel_left,mul_one]
  exact b

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A variable rotation of the exceptional projection. The norm of the difference is at most twice the displacement of the rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

def tilted (P : Submodule ℝ E) (U : Rot E) : E →L[ℝ] E :=
  op U * P.starProjection * op U⁻¹

theorem tilted_bound (P : Submodule ℝ E) (U : Rot E) : ‖tilted P U‖ ≤ 1 := by
  rw [tilted,op_right,op_left]
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact P.norm_starProjection_apply_le _

theorem tilted_apply (P : Submodule ℝ E) (U : Rot E) (x : E) :
    tilted P U x = U (P.starProjection (U.symm x)) := rfl

theorem tilted_change (P : Submodule ℝ E) (U V : Rot E)
    (h : ‖op U-op V‖ ≤ ρ) : ‖tilted P U - tilted P V‖ ≤ 2*ρ := by
  have a : ‖P.starProjection‖ ≤ 1 := by simpa [tilted] using tilted_bound P 1
  have g : ‖op U⁻¹ - op V⁻¹‖ ≤ ρ := by
    change ‖op U.symm-op V.symm‖ ≤ ρ
    rw [← counit,← counit,← map_sub,adjoint.norm_map]
    exact h
  have e : tilted P U-tilted P V = (op U-op V)*P.starProjection*op U⁻¹ +
      op V*(P.starProjection*(op U⁻¹-op V⁻¹)) := by
    rw [tilted,tilted,sub_mul,sub_mul,← mul_assoc,mul_sub]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [op_right]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) a).trans h)
  rw [op_left]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans g)

theorem tilted_shift (P : Submodule ℝ E) (V U : Rot E) :
    tilted P (V*U) = op V * tilted P U * op V⁻¹ := by
  simp only [tilted,mul_inv_rev,map_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Left comparison for a short law gives approximate commutation of the average projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem tilted_mean (law : Law E) (P : Submodule ℝ E) (V : Rot E) :
    law.mean (fun U => tilted P (V*U)) =
      op V * law.mean (tilted P) * op V⁻¹ := by
  simp only [Law.mean,tilted_shift,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem tilted_fix (P : Submodule ℝ E)
    (h : law.Compares A ρ ε ε) (p : 0 ≤ ρ) (q : 0 ≤ ε) :
    Fixed A id (law.mean (tilted P)) (2*ε+(1+ε)*(2*ρ)+2*ε) := by
  intro V hv
  have b :
      ‖law.mean (fun U => tilted P (V*U))-law.mean (tilted P)‖ ≤
        2*ε+(1+ε)*(2*ρ)+2*ε := by
    refine opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    have u (U) : ‖tilted P U z‖ ≤ 1 := (le_opNorm _ _).trans
      ((mul_le_of_le_one_right (by positivity) hz.le).trans (tilted_bound P U))
    have g (U W : Rot E) (d : ‖op U - op W‖ ≤ ρ) :
        ‖tilted P U z-tilted P W z‖ ≤ 2*ρ := by
      rw [← sub_apply]
      exact (le_opNorm _ _).trans
        ((mul_le_of_le_one_right (by positivity) hz.le).trans (tilted_change P U W d))
    simpa only [Law.mean,_root_.sum_apply,smul_apply,sub_apply] using
      h.vector q hv (f := fun U => tilted P U z) u g (by positivity)
  rw [tilted_mean,← op_right V,sub_mul,mul_assoc _ (op V⁻¹),← map_mul,inv_mul_cancel,
    map_one,mul_one,norm_sub_rev] at b
  exact b

theorem tilted_symmetric (law : Law E) (P : Submodule ℝ E) :
    (law.mean (tilted P)).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪law.mean (tilted P) x,y⟫ = ⟪x,law.mean (tilted P) y⟫
  simp only [Law.mean,_root_.sum_apply,smul_apply,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  apply sum_congr rfl
  intro i _
  rw [tilted_apply,tilted_apply,← i.2.symm.inner_map_map (i.2 _) y,
    ← i.2.symm.inner_map_map x (i.2 _),LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,inner_starProjection_left_eq_right]

theorem tilted_mean_norm (law : Law E) (P : Submodule ℝ E) :
    ‖law.mean (tilted P)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ law.total.le)
  apply sum_le_sum
  intro i hi
  rw [norm_smul,Real.norm_of_nonneg (law.pos i hi)]
  exact mul_le_of_le_one_right (law.pos i hi) (tilted_bound _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Express the remaining sum of squares after one more projection as a linear test of that projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem tilted_inner (P : Submodule ℝ E) (U : Rot E) (x : E) :
    ⟪x,tilted P U x⟫ = ‖tilted P U x‖^2 := by
  rw [tilted_apply,← U.symm.inner_map_map x (U _),LinearIsometryEquiv.symm_apply_apply,
    U.norm_map,← real_inner_self_eq_norm_sq,inner_starProjection_left_eq_right]
  rw [starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)]

theorem tilted_test (P : Submodule ℝ E) (U : Rot E) (X : E →L[ℝ] E) :
    ⟪vec X,vec (tilted P U * X)⟫ = ‖vec (tilted P U * X)‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [pair_inner b,mat_vec,mat_vec,vec_norm b]
  exact sum_congr rfl fun _ _ => tilted_inner P U _

theorem tilted_rank (P : Submodule ℝ E) (U : Rot E) :
    ‖vec (tilted P U)‖^2 ≤ (finrank ℝ P:ℝ) := by
  have e : ‖vec (tilted P U)‖^2 = ‖vec (P.starProjection * op U⁻¹)‖^2 := by
    let b := stdOrthonormalBasis ℝ E
    rw [vec_norm b,vec_norm b]
    refine sum_congr rfl fun i _ => ?_
    rw [tilted_apply,U.norm_map]
    rfl
  rw [e]
  refine (pow_le_pow_left₀ (by positivity) ((rows_bound P _).trans
    (mul_le_of_le_one_right (by positivity) (norm_op U⁻¹))) 2).trans_eq ?_
  exact Real.sq_sqrt (by positivity)

theorem tilted_average (law : Law E) (P : Submodule ℝ E) (X : E →L[ℝ] E) :
    ⟪vec X,vec (law.mean (tilted P)*X)⟫ =
      law.mean (fun U => ‖vec (tilted P U * X)‖^2) := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [← tilted_test]
  simp only [Law.mean,pair_inner b,mat_vec,Finset.sum_mul,smul_mul_assoc,_root_.sum_apply,
    smul_apply,inner_sum,real_inner_smul_right,smul_eq_mul,mul_sum]
  rw [sum_comm]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control the quadratic test of the mean by its scalar part. The exceptional row estimate is applied after right multiplication. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem tilt_unit (X : E →L[ℝ] E) (p : ‖X‖ ≤ 1) :
    ‖vec X‖^2 ≤ (finrank ℝ E:ℝ) := by
  refine (vec_bound X).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact pow_le_one₀ (norm_nonneg _) p

theorem tilt_sharp (p : ‖X‖ ≤ 1) (m : ‖M‖ ≤ 2)
    (cut : ‖Qᗮ.starProjection*M‖ ≤ δ) {w : ℝ} (wp : 0 ≤ w)
    (fit : (2*(finrank ℝ Q:ℝ)+finrank ℝ E*δ)*w ≤ finrank ℝ E) :
    |⟪vec X,vec (M*X)⟫*w| ≤ (finrank ℝ E:ℝ) := by
  have a : ‖M*X‖ ≤ 2 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans m)
  have b : ‖Qᗮ.starProjection*(M*X)‖ ≤ δ := by
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p).trans cut)
  have c := rows_test (P := Q) (Y := Q.starProjection*(M*X))
    (fun v => (Q.orthogonalProjectionOnto ((M*X) v)).prop) X
  have z : |⟪vec (Q.starProjection*(M*X)),vec X⟫| ≤ 2*(finrank ℝ Q:ℝ) := by
    refine c.trans (le_trans (mul_le_mul ((rows_bound Q (M*X)).trans
      (mul_le_mul_of_nonneg_left a (by positivity)))
      (mul_le_of_le_one_right (by positivity) p) (by positivity) (by positivity)) ?_)
    rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity),mul_comm]
  have q : |⟪vec (Qᗮ.starProjection*(M*X)),vec X⟫| ≤ (finrank ℝ E:ℝ)*δ := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm (𝕜 := ℝ) (vec (Qᗮ.starProjection*(M*X))) (vec X)).trans ?_
    refine (mul_le_mul (vec_small b) ((vec_small p).trans_eq (mul_one _))
      (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans b))).trans_eq ?_
    rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity)]
  rw [abs_mul,abs_of_nonneg wp,real_inner_comm (vec (M*X)) (vec X)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ wp) fit
  have e := (abs_add_le _ _).trans (add_le_add z q)
  have t : vec (M*X) = vec (Q.starProjection*(M*X)) + vec (Qᗮ.starProjection*(M*X)) := by
    rw [← vec_add,← add_mul,Q.starProjection_orthogonal,add_sub_cancel]
    rfl
  rw [t,inner_add_left]
  exact e

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Removing the unknown scalar by testing the identity and the current product in the same mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem tilt_linear (p : ‖X‖ ≤ 1) (m : ‖M‖ ≤ 1) (s : |θ| ≤ ‖M‖)
    (cut : ‖Qᗮ.starProjection*(M-θ • 1)‖ ≤ δ) {w : ℝ} (wp : 0 ≤ w)
    (fit : (2*(finrank ℝ Q:ℝ)+finrank ℝ E*δ)*w ≤ finrank ℝ E) :
    |(⟪vec X,vec (M*X)⟫ - θ*‖vec X‖^2)*w| ≤ (finrank ℝ E:ℝ) := by
  have a : ‖θ • (1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (opNorm_le_bound _ zero_le_one
      fun x => by simp)).trans (s.trans m)
  have b := tilt_sharp p ((norm_sub_le _ _).trans (by linarith only [m,a])) cut wp fit
  rw [sub_mul,smul_mul_assoc,one_mul,vec_sub,vec_smul,inner_sub_right] at b
  erw [real_inner_smul_right (vec X) (vec X) θ,real_inner_self_eq_norm_sq] at b
  exact b

theorem tilt_effect {x y s d k w : ℝ} (dp : 0 < d) (wp : 0 ≤ w)
    (xp : 0 ≤ x) (lo : |(s-θ*d)*w| ≤ d) (hi : |(y-θ*x)*w| ≤ d)
    (cap : s ≤ k) : y*w*d ≤ k*w*x+d*x+d^2 := by
  have a := (abs_le.mp lo).1
  have b := (abs_le.mp hi).2
  linarith only [mul_le_mul_of_nonneg_right a xp,
    mul_le_mul_of_nonneg_right b dp.le,mul_le_mul_of_nonneg_right cap (mul_nonneg wp xp)]

theorem tilt_mean_effect (P : Submodule ℝ E)
    (dp : 0 < (finrank ℝ E:ℝ)) (p : ‖X‖ ≤ 1)
    (s : |θ| ≤ ‖law.mean (tilted P)‖)
    (cut : ‖Qᗮ.starProjection*(law.mean (tilted P)-θ • 1)‖ ≤ δ)
    {w : ℝ} (wp : 0 ≤ w)
    (fit : (2*(finrank ℝ Q:ℝ)+finrank ℝ E*δ)*w ≤ finrank ℝ E) :
    law.mean (fun U => ‖vec (tilted P U * X)‖^2)*w*finrank ℝ E ≤
      (finrank ℝ P:ℝ)*w*‖vec X‖^2+(finrank ℝ E:ℝ)*‖vec X‖^2+(finrank ℝ E:ℝ)^2 := by
  have one : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x => by simp
  have a := tilt_linear one (tilted_mean_norm law P) s cut wp fit
  have b := tilt_linear p (tilted_mean_norm law P) s cut wp fit
  rw [tilted_average,vec_id_sq] at a
  rw [tilted_average] at b
  refine tilt_effect dp wp (sq_nonneg _) a b (law.mean_le ?_)
  intro U
  rw [mul_one]
  exact tilted_rank P U

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An averaging step drops the remaining squared norm by a factor z. Only short words are used. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem retention_rate {x y k w d z : ℝ} {i : ℕ} (p : 0 < d) (q : 1 ≤ z)
    (xp : 0 ≤ x) (item : 4*k*z ≤ d)
    (fee : 4*z^(i+1) ≤ w) (size : x*z^i ≤ d)
    (cost : y*w*d ≤ k*w*x+d*x+d^2) :
    y*z^(i+1) ≤ d := by
  have zp := zero_lt_one.trans_le q
  have wp := (by positivity : 0 < 4*z^(i+1)).trans_le fee
  have xd := (le_mul_of_one_le_right xp (one_le_pow₀ q)).trans size
  have a := mul_le_mul item size (by positivity) p.le
  have b := mul_le_mul_of_nonneg_right fee (sq_nonneg d)
  have c := mul_le_mul_of_nonneg_right xd (by positivity : 0 ≤ d*z^(i+1))
  apply le_of_mul_le_mul_right _ (mul_pos wp p)
  rw [pow_succ] at b c ⊢
  have m := mul_le_mul_of_nonneg_right cost (pow_nonneg zp.le (i+1))
  rw [pow_succ] at m
  linarith only [m,b,c,mul_le_mul_of_nonneg_right a wp.le,mul_nonneg wp.le (sq_nonneg d)]

omit [FiniteDimensional ℝ E] in
theorem short_min [DecidableEq (Rot E)] {m : ℕ} (one : 1 ∈ A)
    (h : law.Short A m) (f : Rot E → ℝ) : ∃ U ∈ A^m, f U ≤ law.mean f := by
  have ne : law.atoms.Nonempty := by
    by_contra! e
    have u := law.total
    simp [e] at u
  obtain ⟨x,a,b⟩ := exists_min_image law.atoms (fun y => f y.2) ne
  obtain ⟨l,s⟩ := mem_marks.mp (h a)
  refine ⟨x.2,pow_subset_pow_right one l s,?_⟩
  conv_lhs => rw [← law.mean_const (f x.2)]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (b y hy) (law.pos y hy)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A short rotation of a low-rank projection contracts any prescribed residual matrix of small sum of squares. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

def Drops (P : Submodule ℝ E) (S : Finset (Rot E)) (z : ℝ) (m : ℕ) :=
  ∀ i < m, ∀ X : E →L[ℝ] E, ‖X‖ ≤ 1 → ‖vec X‖^2*z^i ≤ (finrank ℝ E:ℝ) →
    ∃ V ∈ S, ‖vec (tilted P V * X)‖^2*z^(i+1) ≤ (finrank ℝ E:ℝ)

theorem drop_projection [DecidableEq (Rot E)] {m q : ℕ} {z w : ℝ}
    (dp : 0 < (finrank ℝ E:ℝ)) (zp : 1 ≤ z)
    (one : 1 ∈ A) (word : law.Short A q)
    (s : |θ| ≤ ‖law.mean (tilted P)‖)
    (cut : ‖Qᗮ.starProjection*(law.mean (tilted P)-θ • 1)‖ ≤ δ)
    (item : 4*(finrank ℝ P:ℝ)*z ≤ finrank ℝ E) (fee : 4*z^m ≤ w)
    (fit : (2*(finrank ℝ Q:ℝ)+finrank ℝ E*δ)*w ≤ finrank ℝ E) :
    Drops P (A^q) z m := by
  intro i hi X p small
  have g : 4*z^(i+1) ≤ w := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ zp hi)
    (by norm_num : (0:ℝ) ≤ 4)).trans fee
  have y := tilt_mean_effect P dp p s cut
    ((mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans zp) _)).trans g) fit
  have c := retention_rate dp zp (sq_nonneg _) item g small y
  obtain ⟨V,h,v⟩ := short_min one word (fun U => ‖vec (tilted P U * X)‖^2)
  exact ⟨V,h,(mul_le_mul_of_nonneg_right v (pow_nonneg (zero_le_one.trans zp) _)).trans c⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Track all probe tests along a word and its inverse before using right translates of the marking. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct

variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V W : Rot E} {δ ε : ℝ}
  {v : (I → D) → E} {b : OrthonormalBasis D ℝ E}

theorem TracksTest.product (a : TracksTest b v V ε) (d : TracksTest b v W δ) :
    TracksTest b v (V*W) (ε+δ) := by
  intro z nz
  have h (i) : ‖W (z i)‖ ≤ Fintype.card D := (W.norm_map _).le.trans (nz i)
  let w := fun i => W (z i)
  change ‖V (W (test b v z))-test b v (fun i => V (W (z i)))‖ ≤ _
  rw [add_mul,add_comm (ε*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (test b v w)) _).trans
    (add_le_add ?_ (a w h))
  rw [← map_sub,V.norm_map]
  exact d z nz

theorem TracksTest.inverse (a : TracksTest b v V ε) : TracksTest b v V⁻¹ ε := by
  intro z nz
  have h (i) : ‖V.symm (z i)‖ ≤ Fintype.card D := (V.symm.norm_map _).le.trans (nz i)
  have y := a (fun i => V.symm (z i)) h
  simp only [LinearIsometryEquiv.apply_symm_apply] at y
  rw [← V.norm_map,map_sub,norm_sub_rev]
  change ‖V (test b v (fun i => V.symm (z i)))-V (V.symm (test b v z))‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {q : ℕ}

theorem test_power (a : ∀ U ∈ S, TracksTest b v U ε) (w : W ∈ S^q) :
    TracksTest b v W (q*ε) := by
  induction q generalizing W with
  | zero =>
    rw [pow_zero] at w
    have h : W = 1 := mem_singleton.mp w
    subst W
    intro z _
    simp
  | succ q ih =>
    rw [pow_succ'] at w
    obtain ⟨U,hu,Y,hy,rfl⟩ := mem_mul.mp w
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (a U hu).product (ih hy)

theorem test_shift (a : ∀ U ∈ S, TracksTest b v U ε) (y : V ∈ S) (w : W ∈ S^q) :
    TracksTest b v (W⁻¹*V*W) ((2*(q:ℝ)+1)*ε) := by
  have d := test_power a w
  rw [show (2*(q:ℝ)+1)*ε = q*ε+ε+q*ε by ring]
  exact (d.inverse.product (a _ y)).product d

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choose the auxiliary averaging law at a precision coarser than the tensor test. Its words will therefore preserve that test at the required absolute precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t i n h q : ℕ} {big : 6000001 ≤ t} {ε : ℝ}
theorem turn_positive (big : 6000001 ≤ t) (i h : ℕ) : 0 < blockTrack t i h :=
  (block_δ big i).trans_le (block_base big i h)

theorem turn_box (big : 6000001 ≤ t) (i h : ℕ) :
    2+blockTrack t i h ≤ tower t 287363*blockTrack t i h := by
  have p := turn_positive big i h
  have v := stage_total big
  have e : (tower t 20850)^(stageCount t+2) ≤ tower t 287363 := by
    rw [tower,tower,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ v).trans
      ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  have k : 3 ≤ tower t 287363*blockTrack t i h := by
    refine le_trans ?_ (mul_le_mul e (block_base big i h) (block_δ big i).le (tower_pos _ _).le)
    change 3 ≤ (tower t 20850)^(stageCount t+2) * gap _ (tower t 20850) i
    unfold gap
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (tower_pos _ _).ne')]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (tower_one _ _))
  have w := mul_le_mul_of_nonneg_right (tower_big big 287363 (by decide)) p.le
  linarith only [k,w]

theorem turn_fee (big : 6000001 ≤ t) (dim : n ≤ t^300001) :
    2*(↑(t^287363*n^2+0+1:ℕ):ℝ) * tower t 20790 ≤ tower t 20810 := by
  let B := tower t 20790
  have p : 1 ≤ B := tower_one _ _
  have g : 4 ≤ B := le_trans (by norm_num) (tower_big big _ (by decide))
  have l : (↑(t^287363:ℕ):ℝ) ≤ B :=
    projected_dim big (Nat.pow_le_pow_right (by omega) (by decide : 287363 ≤ 300001)) _ (by decide)
  have n' : (n:ℝ) ≤ B := projected_dim big dim _ (by decide)
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow n]
  have k := (mul_le_mul l (pow_le_pow_left₀ (by positivity) n' 2)
    (by positivity) (zero_le_one.trans p)).trans_eq (pow_succ' _ 2).symm
  change (↑(t^287363:ℕ):ℝ)*(n:ℝ)^2 ≤ B^3 at k
  calc
    _ ≤ B^4*B := by
      apply mul_le_mul_of_nonneg_right _ (tower_pos _ _).le
      rw [pow_succ' B 3]
      linarith only [k,one_le_pow₀ p (n := 3),mul_le_mul_of_nonneg_right g
        (show 0 ≤ B^3 by positivity)]
    _ = B^5 := (pow_succ _ _).symm
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem turn_integer (p : 0 < ε) (sm : ε ≤ 1) :
    ∃ j : ℕ, 1 ≤ (j:ℝ)*ε ∧ (j:ℝ)*ε ≤ 2 := by
  refine ⟨⌊ε⁻¹⌋₊+1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  have m := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr p.le)) p.le
  have k := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ε⁻¹).le p.le
  rw [inv_mul_cancel₀ p.ne'] at k m
  exact ⟨k,by linarith⟩

theorem turn_length (big : 6000001 ≤ t) (dim : n ≤ t^300001) (i h : ℕ)
    (step : (q:ℝ)*(blockTrack t i h*tower t 20810) ≤ 2) :
    let L := t^287363*n^2+0+1
    (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 20790)⁻¹ ∧ q*L ≤ 2^(t^287363) := by
  intro L
  have p := turn_positive big i h
  have width : (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 20790)⁻¹ := by
    rw [← one_div,le_div_iff₀ (tower_pos _ _)]
    apply le_of_mul_le_mul_right _ (tower_pos t 20810)
    calc
      _ = (q*(blockTrack t i h*tower t 20810))*(L*tower t 20790) := by rw [Nat.cast_mul]; ring
      _ ≤ 2*(L*tower t 20790) :=
        mul_le_mul_of_nonneg_right step (mul_nonneg (by positivity) (tower_pos _ _).le)
      _ ≤ _ := by rw [← mul_assoc,one_mul]; exact turn_fee big dim
  refine ⟨width,?_⟩
  have le : (↑(q*L:ℕ):ℝ) ≤ tower t 287363 := by
    apply le_of_mul_le_mul_right _ p
    exact width.trans ((inv_le_one_of_one_le₀ (tower_one _ _)).trans
      ((by linarith : 1 ≤ 2+blockTrack t i h).trans (turn_box big i h)))
  exact Nat.cast_le (α := ℝ) |>.mp (by rw [Nat.cast_pow (2:ℕ),Nat.cast_ofNat]; exact le)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A short conjugation preserves the tensor accurately enough for the original sign arrays. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t i n h q : ℕ} {big : 6000001 ≤ t} {ε : ℝ}
theorem turn_tiny (big : 6000001 ≤ t) (hi : i < stageCount t) (h₀ : h ≤ 2) :
    blockTrack t i h*tower t 20810 ≤ (tower t 20550)⁻¹ := by
  let B := tower t 20835
  have bp : 1 ≤ B := tower_one _ _
  have p := (block_δ big i).le.trans (block_base big i h)
  have a := stepError_hold (le_trans (by norm_num) (tower_big big 20835 (by decide)))
    (block_δ big i).le (block_limit big i) h₀
  have b : 20*B^6*blockTrack t i h ≤ 1 :=
    a.2.trans ((stageCount_range big hi).2.trans (by norm_num))
  rw [← one_div,le_div_iff₀ (tower_pos _ _),mul_assoc,mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ p).trans b
  calc
    _ ≤ B*B := mul_le_mul (tower_mono big (by decide)) (tower_mono big (by decide))
      (tower_pos _ _).le (zero_le_one.trans bp)
    _ ≤ B^6 := by rw [← sq]; exact pow_le_pow_right₀ bp (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

theorem turn_short_move (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (bound : (q:ℝ)*blockTrack t i h ≤ (tower t 20790)⁻¹) :
    (2*(q:ℝ)+1)*(blockTrack t i h*tower t 20775) ≤ (tower t 20550)⁻¹ := by
  have p := turn_positive big i h
  have a := turn_tiny big hi st
  have b : blockTrack t i h ≤ (tower t 20790)⁻¹ := by
    rw [← one_div,le_div_iff₀ (tower_pos _ _)]
    exact (mul_le_mul_of_nonneg_left (tower_mono big (by decide)) p.le).trans
      (a.trans (inv_le_one_of_one_le₀ (tower_one _ _)))
  have g : (2*(q:ℝ)+1)*blockTrack t i h ≤ 3*(tower t 20790)⁻¹ := by
    linarith only [b,bound]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right g (tower_pos _ _).le).trans ?_
  rw [mul_right_comm,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have e := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big 20775 (by decide))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right e (tower_pos _ _).le)
    (tower_mono big (by decide : 20550 ≤ 20775)) (tower_pos _ _).le
    (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le)).trans ?_
  rw [← sq,← pow_succ]
  exact tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
