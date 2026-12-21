/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterCooling
public import PowerGap.ShorterResidualMoment

/-! Second moments as Hilbert tensors. A unit-ball valued continuous map needs no integrability assumption beyond continuity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable {f₁ f₂ : F → F}

def moment (f : F → F) := ∫ g, dyad (f g) ∂stdGaussian F

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem dyad_cont : Continuous (dyad (F := F)) := by
  unfold dyad
  fun_prop

theorem dyad_int (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => dyad (f g)) (stdGaussian F) :=
  unit_integrable (dyad_cont.comp hf).aestronglyMeasurable (fun g => dyad_le (b g))

omit [BorelSpace F] in
theorem moment_bound (b : ∀ g, ‖f g‖ ≤ 1) : ‖moment f‖ ≤ 1 :=
  integral_uniform (fun g => dyad_le (b g))

theorem moment_eq (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    ⟪moment f,dyad z⟫ = ∫ g, ⟪f g,z⟫^2 ∂stdGaussian F := by
  unfold moment
  rw [inner_avg (dyad_int hf b)]
  simp only [dyad_inner]

theorem moment_length (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    ⟪moment f,vec (1 : F →L[ℝ] F)⟫ = ∫ g, ‖f g‖^2 ∂stdGaussian F := by
  unfold moment
  rw [inner_avg (dyad_int hf b)]
  simp only [dyad_id]

theorem moment_test (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    ⟪mat (moment f) z,z⟫ = ∫ g, ⟪f g,z⟫^2 ∂stdGaussian F := by
  rw [mat_inner]
  exact moment_eq hf b z

theorem moment_psd (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    0 ≤ ⟪mat (moment f) z,z⟫ := by
  rw [moment_test hf b]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem moment_symmetric (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (mat (moment f)).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪mat (moment f) x,y⟫ = ⟪x,mat (moment f) y⟫
  rw [real_inner_comm _ x,mat_inner,mat_inner,moment,inner_avg (dyad_int hf b),
    inner_avg (dyad_int hf b)]
  simp only [dyad,inner_tmul,mul_comm]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A common covariance bound for the transverse residuals, averaged over the chosen input basis. The constant is eight with clipping at the root mean square radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable [Nonempty I]

variable [Nontrivial F]

theorem residual_upper (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (unit : ‖z‖ = 1) :
    ⟪moment (transverse ν L x M),dyad z⟫ ≤
      2*⟪interim ν L x M,dyad z⟫ + 2/dR F := by
  rw [moment_eq (transverse_cont ν lp p M) (transverse_le ν L p M),
    interim_inner ν lp p]
  have a : Integrable (fun g => 2*⟪matrixAt ν L x M g,dyad z⟫) (stdGaussian F) :=
    ((matrix_int ν lp p M).inner_const (dyad z)).const_mul _
  have b : Integrable (fun g => 2*(⟪z,g⟫^2/dR F)) (stdGaussian F) :=
    ((gauss_coord_int z).div_const _).const_mul _
  refine (integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _))
    (a.add b) (.of_forall (fun g => transverse_sq ν L p M g z))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_const_mul,integral_const_mul,integral_div,gauss_sq,
    unit,one_pow,← mul_div_assoc,mul_one]

theorem residual_global (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M)
    (unit : ‖z‖ = 1) :
    (univ.expect fun i => ⟪moment (transverse ν L (e i) M),dyad z⟫) ≤ 8/dR F := by
  have h := expect_le_expect (s := univ) (fun i _ =>
    residual_upper ν lp (e.orthonormal.norm_eq_one i).le M unit)
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect] at h
  have w := mixture_axis e lp large fix unit
  rw [mixture,vAvg_inner] at w
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2))
    le_rfl).trans_eq ?_)
  ring

theorem residual_subspace (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M)
    (Q : Submodule ℝ F) :
    (univ.expect fun i =>
      ∫ g, ‖Q.starProjection (transverse ν L (e i) M g)‖^2 ∂stdGaussian F) ≤
      (finrank ℝ Q:ℝ)*(8/dR F) := by
  let j := stdOrthonormalBasis ℝ Q
  have y (i : I) :
      (∫ g, ‖Q.starProjection (transverse ν L (e i) M g)‖^2 ∂stdGaussian F) =
        ∑ k, ⟪moment (transverse ν L (e i) M),dyad (j k : F)⟫ := by
    let f := transverse ν L (e i) M
    have p := (e.orthonormal.norm_eq_one i).le
    have m := transverse_cont ν lp p M
    have n := transverse_le ν L p M
    have t (k) : Integrable (fun g => ⟪f g,(j k : F)⟫^2) (stdGaussian F) := by
      have v : ‖(j k:F)‖ ≤ 1 := (j.orthonormal.norm_eq_one _).le
      refine unit_integrable (c := 1) ((m.inner continuous_const).pow 2).aestronglyMeasurable ?_
      intro g
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ((inner_estimate _ v).trans (n g))
    simp_rw [moment_eq m n]
    rw [← integral_finsetSum univ (fun k _ => t k)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    change ‖Q.orthogonalProjectionOnto (f g)‖^2 = _
    rw [← parseval_real j]
    apply sum_congr rfl
    intro k _
    rw [← Q.adjoint_subtypeL,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    rfl
  simp_rw [y]
  rw [expect_sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun k _ =>
      residual_global e lp large fix (z := (j k : F)) (j.orthonormal.norm_eq_one k)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Removing the rotated penalty costs only a polynomial factor in the error. This gives uniform approximate equivariance of the transverse field on the whole input space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

theorem slow_penalty (big : 6000001 ≤ t) (k : ℕ) :
    68*slack big k 100 + 4*temp t*(temp t*(68*slack big k 100)) ≤ slack big k 101 := by
  have a : 340*temp t^2 ≤ tower t 100 := by
    have h : 340 ≤ tower t 90 := le_trans (by norm_num) (tower_big big _ (by decide))
    refine (mul_le_mul h (pow_le_pow_left₀ (temp_pos big).le (temp_le big 90 (by decide)) 2)
      (sq_nonneg _) (tower_pos _ _).le).trans ?_
    rw [← pow_succ']
    exact tower_raise big (by decide) (by omega)
  have c : 68+272*temp t^2 ≤ tower t 100 := by
    linarith only [a,one_le_pow₀ (temp_one big) (n := 2)]
  linarith only [slack_grows big k (by decide : 100 < 101) c]

theorem WeakLaw.field_rot (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) (g : F) (v : V ∈ P) :
    ‖V (fieldAt ν (temp t) x M g)-fieldAt ν (temp t) x M (V g)‖ ≤ slack big k 101 := by
  have lp := temp_pos big
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (fieldAt ν (temp t) x (adRot V M) (V g)) _).trans ?_
  refine le_trans (add_le_add (a.field_shift p (penalty_norm e lp fix) g v) ?_)
    (slow_penalty big k)
  rw [norm_sub_rev]
  exact (response_change_penalty ν lp.le p (reward (temp t) (V g)) M (adRot V M)).trans
    (mul_le_mul_of_nonneg_left (a.penalty_shift fix v) (by positivity))

theorem WeakLaw.transverse_rot [Nontrivial F] (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) (g : F) (v : V ∈ P) :
    ‖V (transverse ν (temp t) x M g)-transverse ν (temp t) x M (V g)‖ ≤ slack big k 101 := by
  unfold transverse offAxis
  rw [← away_rot,radial_rot]
  exact (away_lipschitz (((V.norm_map _).le.trans
    (radial_small (Real.sqrt_pos.mpr dR_pos) _))) _ _).trans (a.field_rot p fix g v)

omit [DecidableEq (Rot F)] in
theorem moment_fixed (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (v : ∀ g, ‖V (f g)-f (V g)‖ ≤ δ) : commError (mat (moment f)) V ≤ 2*δ := by
  have w (g : F) : ‖adRot V (dyad (f g))-dyad (f (V g))‖ ≤ 2*δ := by
    rw [← dyad_rot]
    exact (dyad_sub ((V.norm_map _).le.trans (b g)) (b _)).trans
      (mul_le_mul_of_nonneg_left (v g) (by norm_num))
  have l : ‖adRot V (moment f)-moment f‖ ≤ 2*δ :=
    average_motion V (adRot V) (dyad_int hf b) (dyad_int hf b) w
  have m : mat (adRot V (moment f)) = op V*mat (moment f)*op V⁻¹ := mat_act V _
  rw [commError_as_conjugate,norm_sub_rev,← m,← map_sub]
  exact (mat_op _).trans l

theorem WeakLaw.fixed_residual [Nontrivial F] (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    Fixed P id (mat (moment (transverse ν (temp t) x M))) (slack big k 102) := by
  intro V v
  exact (moment_fixed (transverse_cont ν (temp_pos big) p M) (transverse_le ν _ p M)
    (fun g => a.transverse_rot p fix g v)).trans
      (slack_grows big k (by decide) (le_trans (by norm_num) (tower_big big _ (by decide))))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Reserve a common subspace for all small approximately invariant projections. The choice depends only on the weak alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t k m j q d : ℕ} {big : 6000001 ≤ t}

theorem weak_space (big : 6000001 ≤ t) (large : t^293598 ≤ d) :
    3*(2*t^280668) ≤ d := by
  have p : 0 < t := by omega
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 6 ≤ t)).trans
    ((pow_succ' t 280668).symm.le.trans ((Nat.pow_le_pow_right p (by decide)).trans large))

theorem weak_capture_cost (big : 6000001 ≤ t) (k : ℕ) (dim : d ≤ t^300000) :
    (d:ℝ)^2 * (((tower t 40)⁻¹)⁻¹*(tower t 30*slack big k 110)) ≤ (weak big).τ k := by
  rw [inv_inv,← mul_assoc (tower t 40),← mul_assoc]
  refine (slack_grows big k (by decide : 110 < 111) ?_).trans
    (slack_bound big k (by decide))
  have c := tower_pos t 40
  have y := tower_pos t 30
  calc
    _ ≤ (tower t 40)^2 * (tower t 40*tower t 40) := by
      gcongr
      · exact weak_dim big dim _ (by decide)
      · exact tower_mono big (by decide)
    _ = (tower t 40)^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem weak_capture_small (big : 6000001 ≤ t) (dim : d ≤ t^300000) :
    tower t 30*((d:ℝ)*(tower t 40)⁻¹) ≤ ((tower t 10)⁻¹)^2/4 := by
  let B := tower t 30
  have bp : 0 < B := tower_pos _ _
  have c : 4 ≤ B := le_trans (by norm_num) (tower_big big 30 (by decide))
  have d' : (d:ℝ) ≤ B := weak_dim big dim 30 (by decide)
  have a : tower t 10 ≤ B := tower_mono big (by decide)
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (pow_pos (tower_pos _ _) _) (by norm_num)),one_mul]
  have p := tower_pos t 10
  calc
    _ ≤ B*B*(B^2*B) := by gcongr
    _ = B^5 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem weak_capture_large (big : 6000001 ≤ t) (dim : d ≤ t^300000) :
    (d:ℝ) < tower t 30*(((tower t 10)⁻¹)^2/4) := by
  let B := tower t 10
  have bp : 0 < B := tower_pos _ _
  have c : 4 < B := lt_of_lt_of_le (by norm_num) (tower_big big 10 (by decide))
  have d' : (d:ℝ) ≤ B := weak_dim big dim 10 (by decide)
  rw [inv_pow,← one_div,div_div,← mul_div_assoc,mul_one,
    lt_div_iff₀ (mul_pos (pow_pos bp _) (by norm_num))]
  calc
    _ ≤ B*(B^2*4) := by gcongr
    _ < B*(B^2*B) := by gcongr
    _ = B^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A common subspace captures every small projection that is approximately fixed by the weak letters. This uses no Gaussian hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

omit [MeasurableSpace F] [BorelSpace F] [DecidableEq (Rot F)] in
theorem WeakFamily.dim (a : WeakFamily big k u B) : finrank ℝ F ≤ t^300000 :=
  (Nat.le_add_right _ _).trans a.room

omit [MeasurableSpace F] [BorelSpace F] in
theorem WeakFamily.rotation_rigid (a : WeakFamily big k u B) :
    Rigid (relatives u B) (fun V => op V) (t^280668) ((weak big).τ k) := by
  obtain ⟨b,h⟩ := a.ne
  have rig : Rigid u (fun i => op ((B b)⁻¹*B i)) (t^280668) ((weak big).τ k) :=
    a.rigid.rigid (Subset.rfl) (Nat.le_mul_of_pos_left _ (by positivity)) h
  intro Q p
  exact rig Q (fun i hi => p _ (mem_image.mpr ⟨(b,i),mem_product.mpr ⟨h,hi⟩,rfl⟩))

omit [MeasurableSpace F] [BorelSpace F] in
theorem WeakFamily.large_rigid (a : WeakFamily big k u B) :
    Rigid (relatives u B) (fun V => op V) (2*t^280668) ((weak big).τ k) := by
  intro Q p
  rcases a.rotation_rigid Q p with e|e
  · exact .inl (e.trans_le (Nat.le_mul_of_pos_left _ (by decide)))
  · exact .inr (e.trans_le (Nat.le_mul_of_pos_left _ (by decide)))

omit [MeasurableSpace F] [BorelSpace F] in
theorem WeakFamily.common (a : WeakFamily big k u B) :
    ∃ Q : Submodule ℝ F, finrank ℝ Q ≤ 2*t^280668 ∧
      Captures (relatives u B) id (2*t^280668) (slack big k 110) (tower t 10)⁻¹ Q := by
  apply CaptureBudget.common (m := 2^(t^30)) (g := (tower t 40)⁻¹)
    (τ := (weak big).τ k)
  refine ⟨a.large_rigid,weak_space big a.rank,(slack_pos _ _ _).le,
    inv_pos.mpr (tower_pos _ _),?_,inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
  all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
  · exact weak_capture_cost big k a.dim
  · exact weak_capture_small big a.dim
  · exact weak_capture_large big a.dim

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! For each input direction cut the covariance of the transverse residual at its median, away from an exceptional subspace. Every exceptional subspace is captured by the same projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

theorem median_gap (big : 6000001 ≤ t) (k : ℕ) {d : ℕ} (dim : d ≤ t^300000) :
    (d:ℝ)^2 * (((tower t 5)⁻¹)⁻¹ * slack big k 102) ≤ slack big k 103 := by
  rw [inv_inv,← mul_assoc]
  refine slack_grows big k (by decide) ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (weak_dim big dim 5 (by decide)) 2) (tower_pos t 5).le).trans ?_
  rw [← pow_succ]
  exact tower_raise big (by decide) (by omega)

theorem median_width (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^300000) :
    (d:ℝ)*(tower t 5)⁻¹ ≤ (tower t 4)⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right (weak_dim big dim 4 (by decide))
    (tower_pos t 4).le).trans ?_
  rw [← sq]
  exact tower_raise big (by decide) (by omega)

structure MedianCut (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (f : F → F)
    (T : Submodule ℝ F) : Prop where
  rank : finrank ℝ T ≤ 2*t^280668
  stable : Fixed P id T.starProjection (slack big k 103)
  scalar : ∃ θ : ℝ, ‖Tᗮ.starProjection * (mat (moment f) - θ • 1)‖ ≤ (tower t 4)⁻¹

theorem WeakFamily.cut [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    ∃ T, MedianCut big k (relatives u B) (transverse ν (temp t) x M) T := by
  have space := weak_space big a.rank
  have rp : 0 < t^280668 := pow_pos (by omega) _
  have symm := moment_symmetric (transverse_cont ν (temp_pos big) p M)
    (transverse_le ν (temp t) p M)
  have near := median_gap big k a.dim
  obtain ⟨θ,T,_,rank,c,res⟩ := a.rotation_rigid.median rp (by omega) symm
    (law.fixed_residual p fix) (inv_pos.mpr (tower_pos _ _))
    (near.trans (slack_bound big k (by decide)))
  exact ⟨T,rank.le,fun V h => (c V h).trans near,θ,res.trans (median_width big a.dim)⟩

omit [MeasurableSpace F] [BorelSpace F] [DecidableEq (Rot F)] in
theorem capture_sq {m : ℕ} (a : Captures P id m s δ Q) (rank : finrank ℝ T ≤ m)
    (c : Fixed P id T.starProjection s) (dp : 0 ≤ δ) (p : ‖y‖ ≤ 1) :
    ‖T.starProjection y‖^2 ≤ 2*‖Q.starProjection y‖^2 + 2*δ^2 := by
  have l := a.unit rank c (Qᗮ.starProjection_apply_mem y)
  have d := l.trans (mul_le_of_le_one_right dp ((Qᗮ.norm_starProjection_apply_le y).trans p))
  have b : ‖T.starProjection y‖ ≤ ‖Q.starProjection y‖ + δ := by
    nth_rw 1 [← starProjection_add_starProjection_orthogonal (K := Q) y]
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (T.norm_starProjection_apply_le _) d)
  exact (pow_le_pow_left₀ (norm_nonneg _) b _).trans (by
    linarith only [sq_nonneg (‖Q.starProjection y‖-δ)])

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Discard the basis vectors for which the projection onto the common exceptional space is too large on average. The discarded fraction fits the cap-counting budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t : ℕ}

theorem few_large {I : Type} [Fintype I] [Nonempty I] {m : I → ℝ}
    {a b : ℝ} (p : 0 < a) (n : ∀ i, 0 ≤ m i) (c : univ.expect m ≤ b*a) :
    ∃ s : Finset I, (s.card:ℝ) ≤ (Fintype.card I:ℝ)*b ∧ ∀ i ∉ s, m i ≤ a := by
  classical
  let s := univ.filter fun i => a < m i
  refine ⟨s,?_,fun i hi => le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at c
  have u : (s.card:ℝ)*a = ∑ _j ∈ s, a := by rw [sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ p
  rw [u]
  refine le_trans ?_ (c.trans_eq (by ring))
  exact (sum_le_sum (fun j hj => (mem_filter.mp hj).2.le)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => n _)

theorem few_budget (big : 6000001 ≤ t) {m d : ℕ}
    (r : m ≤ 2*t^280668) (dim : t^293598 ≤ d) :
    (m:ℝ)*(8/(d:ℝ)) ≤ 1/16*invPower t 12922 := by
  have rp : 0 < (d:ℝ) := lt_of_lt_of_le (power_pos big 293598) (Nat.cast_le.mpr dim)
  have z : (m:ℝ) ≤ 2*power t 280668 := by unfold power; exact_mod_cast r
  have w := invPower_pos big 12922
  rw [← mul_div_assoc,div_le_iff₀ rp]
  refine (mul_le_mul_of_nonneg_right z (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show power t 293598 ≤ (d:ℝ) from Nat.cast_le.mpr dim)
    (show 0 ≤ 1/16*invPower t 12922 by positivity))
  rw [div_mul_eq_mul_div,one_mul,invPower,div_mul_eq_mul_div,
    le_div_iff₀ (by norm_num),← div_eq_inv_mul,le_div_iff₀ (power_pos big _)]
  rw [show 2*power t 280668*8*16*power t 12922 =
    256*(power t 280668*power t 12922) by ring,power_mul]
  exact power_gain big (by decide) (by norm_num)

theorem few_removed (big : 6000001 ≤ t) :
    2*invPower t 12922 + 2*((tower t 10)⁻¹)^2 ≤ invPower t 12920 := by
  have p := tower_pos t 10
  have v := inv_pos.mpr p
  have g : ((tower t 10)⁻¹)^2 ≤ invPower t 12922 := by
    refine (sq_le v.le ((inv_le_one₀ p).mpr (tower_one _ _))).trans ?_
    exact (inv_le_inv₀ p (power_pos big _)).mpr (polynomial_le_tower big (by decide) _ (by decide))
  linarith only [g,invPower_gain big (by decide : 12920 < 12922)
    (by norm_num : (4:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! After projecting off the median exception the mean square loss fits the budget for every input apart from a small list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

def meanSq (f : F → F) : ℝ := ∫ g, ‖f g‖^2 ∂stdGaussian F

def projected (T : Submodule ℝ F) (f : F → F) (g : F) := T.starProjection (f g)

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem projected_cont (T : Submodule ℝ F) (c : Continuous f) : Continuous (projected T f) :=
  T.starProjection.continuous.comp c

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem projected_le (T : Submodule ℝ F) (b : ∀ g, ‖f g‖ ≤ 1) (g : F) :
    ‖projected T f g‖ ≤ 1 := (T.norm_starProjection_apply_le _).trans (b g)

omit [DecidableEq (Rot F)] in
theorem meanSq_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => ‖f g‖^2) (stdGaussian F) :=
  unit_integrable (c.norm.pow 2).aestronglyMeasurable (c := 1)
    fun g => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (pow_le_one₀ (norm_nonneg _) (b g))

omit [DecidableEq (Rot F)] in
theorem MedianCut.removed (a : MedianCut big k P f T)
    (h : Captures P id (2*t^280668) (slack big k 110) (tower t 10)⁻¹ Q)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (ok : meanSq (projected Q f) ≤ invPower t 12922) :
    meanSq (projected T f) ≤ invPower t 12920 := by
  have v := (meanSq_int (projected_cont Q c) (projected_le Q b)).const_mul 2
  have z := integrable_const (μ := stdGaussian F) (2*((tower t 10)⁻¹)^2)
  have stable : Fixed P id T.starProjection (slack big k 110) :=
    fun V p => (a.stable V p).trans (slack_mono _ _ (by decide))
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (v.add z)
    (.of_forall fun g => capture_sq h a.rank stable (inv_pos.mpr (tower_pos _ _)).le
      (b g))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add v z,integral_const_mul,integral_const,probReal_univ,one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left ok (by norm_num)) le_rfl).trans (few_removed big)

theorem WeakFamily.good_inputs [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (fix : correction e ν (temp t) M = M) :
    ∃ s : Finset I, (s.card:ℝ) ≤ (Fintype.card I:ℝ)*(1/16) ∧
      ∀ i ∉ s, ∃ T, MedianCut big k (relatives u B) (transverse ν (temp t) (e i) M) T ∧
        meanSq (projected T (transverse ν (temp t) (e i) M)) ≤ invPower t 12920 := by
  obtain ⟨Q,r,h⟩ := a.common
  let m (i : I) := meanSq (projected Q (transverse ν (temp t) (e i) M))
  have p (i : I) : 0 ≤ m i := integral_nonneg (fun _ => sq_nonneg _)
  have u := (residual_subspace e (temp_pos big) (temp_dim a.dim) fix Q).trans
    (few_budget big r a.rank)
  obtain ⟨s,z,d⟩ := few_large (invPower_pos big _) p u
  refine ⟨s,z,fun i hi => ?_⟩
  have q := (e.orthonormal.norm_eq_one i).le
  obtain ⟨T,b⟩ := a.cut law q fix
  exact ⟨T,b,b.removed h (transverse_cont ν (temp_pos big) q M)
    (transverse_le ν _ q M) (d i hi)⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Uniform control of the projected field at all Gaussian inputs. The commutator error is used just at the letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem transverse_move [Nontrivial F] (ν : Law F) (lp : 1 ≤ L) (p : ‖x‖ ≤ 1)
    (M : F ⊗[ℝ] F) (g h : F) :
    ‖transverse ν L x M g-transverse ν L x M h‖ ≤ 12*L*‖g-h‖ := by
  have d : 1 ≤ √(dR F) := Real.one_le_sqrt.mpr dR_one
  have y := zero_lt_one.trans_le d
  have z := (le_mul_of_one_le_left (norm_nonneg _) d).trans (radial_move y g h)
  refine (away_move (radial_small y g) (radial_small y h)
    (response_le ν L M (reward L h) p) (fieldAt ν L x M g)).trans ?_
  have c := field_move ν (zero_lt_one.trans_le lp) p M g h
  change ‖fieldAt ν L x M g-fieldAt ν L x M h‖ + 2*_ ≤ _
  linarith only [c,z,le_mul_of_one_le_left (norm_nonneg (g-h)) lp]

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem projected_rot (p : ‖f g‖ ≤ 1) (c : commError T.starProjection V ≤ a)
    (b : ‖V (f g)-f (V g)‖ ≤ r) :
    ‖V (projected Tᗮ f g)-projected Tᗮ f (V g)‖ ≤ a+r := by
  have d : ‖Tᗮ.starProjection * op V-op V*Tᗮ.starProjection‖ ≤ a := by
    rw [opposite,norm_sub_rev]
    exact c
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Tᗮ.starProjection (V (f g))) _).trans
    (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) p).trans d)
  · rw [projected,← map_sub]
    exact (Tᗮ.norm_starProjection_apply_le _).trans b

structure SmoothField (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (f : F → F) : Prop where
  cont : Continuous f
  bound : ∀ g, ‖f g‖ ≤ 1
  move : ∀ g h, ‖f g-f h‖ ≤ 12*power t 910000*‖g-h‖
  rot : ∀ V ∈ P, ∀ g, ‖V (f g)-f (V g)‖ ≤ slack big k 104

theorem MedianCut.smooth [Nontrivial F] (law : WeakLaw big k P ν)
    (p : ‖x‖ ≤ 1) (fix : correction e ν (temp t) M = M)
    (a : MedianCut big k P (transverse ν (temp t) x M) T) :
    SmoothField big k P (projected Tᗮ (transverse ν (temp t) x M)) := by
  have b := transverse_le ν (temp t) p M
  refine ⟨projected_cont _ (transverse_cont ν (temp_pos big) p M),
    projected_le _ b,fun g h => ?_,fun V hv g => ?_⟩
  · rw [projected,projected,← map_sub]
    refine (Tᗮ.norm_starProjection_apply_le _).trans
      ((transverse_move ν (temp_one big) p M g h).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (power_mono big (by decide : 900000 ≤ 910000)) (by norm_num))
      (norm_nonneg _)
  · refine (projected_rot (b g) (a.stable _ hv) (law.transverse_rot p fix g hv)).trans ?_
    have l : 2 ≤ tower t 103 := le_trans (by norm_num) (tower_big big _ (by decide))
    linarith only [slack_grows big k (by decide : 103 < 104) l,
      slack_mono big k (by decide : 101 ≤ 103)]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Radial truncation of the transverse field and quantitative control of its modulus of continuity and its covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

def boosted (t : ℕ) (f : F → F) (g : F) := radial (invPower t 6440) (f g)

theorem boost_cont (big : 6000001 ≤ t) (c : Continuous f) : Continuous (boosted t f) :=
  (radial_cont (invPower_pos big _)).comp c

theorem boost_le (big : 6000001 ≤ t) (f : F → F) (g : F) : ‖boosted t f g‖ ≤ 1 :=
  radial_small (invPower_pos big _) _

omit [InnerProductSpace ℝ F] in
theorem boost_scale (big : 6000001 ≤ t) (x : F) :
    (max (invPower t 6440) ‖x‖)⁻¹ ≤ power t 6440 := by
  refine ((inv_le_inv₀ (radial_pos (invPower_pos big _) x) (invPower_pos big _)).mpr
    (le_max_left _ _)).trans_eq ?_
  rw [invPower,inv_inv]

theorem boost_axis (big : 6000001 ≤ t) (f : F → F) (g z : F) :
    ⟪boosted t f g,z⟫^2 ≤ power t 12880*⟪f g,z⟫^2 := by
  rw [boosted,radial,real_inner_smul_left,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (inv_pos.mpr (radial_pos (invPower_pos big _) _)).le
    (boost_scale big _) 2).trans_eq (by rw [sq,power_mul])

theorem boost_move (big : 6000001 ≤ t) (g h : F) :
    2*‖radial (invPower t 6440) g-radial (invPower t 6440) h‖ ≤ power t 6441*‖g-h‖ := by
  have a := radial_move (invPower_pos big 6440) g h
  rw [invPower,inv_mul_le_iff₀ (power_pos big _)] at a
  refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have p := mul_le_mul_of_nonneg_right (power_gain big (by decide : 6440 < 6441)
    (by norm_num : (4:ℝ) ≤ 6000001)) (norm_nonneg (g-h))
  linarith only [p]

variable [Nontrivial F] [FiniteDimensional ℝ F]

theorem boost_transverse_move (big : 6000001 ≤ t) (ν : Law F) (p : ‖x‖ ≤ 1)
    (M : F ⊗[ℝ] F) (g h : F) :
    ‖boosted t (transverse ν (temp t) x M) g-boosted t (transverse ν (temp t) x M) h‖ ≤
      12*power t 910000*‖g-h‖ := by
  have a := transverse_move ν (temp_one big) p M g h
  refine (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
    ((boost_move big _ _).trans
      ((mul_le_mul_of_nonneg_left a (power_pos big _).le).trans ?_))
  rw [← mul_assoc,mul_left_comm (power t 6441) 12,temp,power_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_mono big (by decide)) (by norm_num)) (norm_nonneg _)

variable [DecidableEq (Rot F)]
  [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

theorem WeakLaw.boost_rot (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) (g : F) (v : V ∈ P) :
    ‖V (boosted t (transverse ν (temp t) x M) g)-
      boosted t (transverse ν (temp t) x M) (V g)‖ ≤ slack big k 102/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,boosted,boosted,← radial_rot]
  refine (boost_move big _ _).trans ((mul_le_mul_of_nonneg_left (a.transverse_rot p fix g v)
    (power_pos big _).le).trans ?_)
  exact slack_grows big k (by decide) (polynomial_le_tower big (by decide) _ (by decide))

theorem WeakLaw.fixed_boost (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    Fixed P id (mat (moment (boosted t (transverse ν (temp t) x M)))) (slack big k 102) := by
  intro V v
  exact (moment_fixed (boost_cont big (transverse_cont ν (temp_pos big) p M))
    (boost_le big _) (fun g => a.boost_rot p fix g v)).trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
