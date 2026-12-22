/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalRadialField
public import PowerGap.PilotPrelude

/-! Make the cut on the rescaled field. The common exceptional space controls the unscaled field for the same inputs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem WeakFamily.boost_cut [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    ∃ T, MedianCut big k (relatives u B) (boosted t (transverse ν (temp t) x M)) T := by
  have space := weak_space big a.rank
  have rp : 0 < t^280668 := pow_pos (by omega) _
  have symm := moment_symmetric (boost_cont big (transverse_cont ν (temp_pos big) p M))
    (boost_le big _)
  have near := median_gap big k a.dim
  obtain ⟨θ,T,_,rank,c,res⟩ := a.rotation_rigid.median rp (by omega) symm
    (law.fixed_boost p fix) (inv_pos.mpr (tower_pos _ _))
    (near.trans (slack_bound big k (by decide)))
  exact ⟨T,rank.le,fun V h => (c V h).trans near,θ,res.trans (median_width big a.dim)⟩

omit [DecidableEq (Rot F)] in
theorem MedianCut.removed_other {v : F → F} (a : MedianCut big k P v T)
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

theorem WeakFamily.boost_inputs [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (fix : correction e ν (temp t) M = M) :
    ∃ s : Finset I, (s.card:ℝ) ≤ (Fintype.card I:ℝ)*(1/16) ∧
      ∀ i ∉ s, ∃ T, MedianCut big k (relatives u B) (boosted t (transverse ν (temp t) (e i) M)) T ∧
        meanSq (projected T (transverse ν (temp t) (e i) M)) ≤ invPower t 12920 := by
  obtain ⟨Q,r,h⟩ := a.common
  let m (i : I) := meanSq (projected Q (transverse ν (temp t) (e i) M))
  have p (i : I) : 0 ≤ m i := integral_nonneg (fun _ => sq_nonneg _)
  have u := (residual_subspace e (temp_pos big) (temp_dim a.dim) fix Q).trans
    (few_budget big r a.rank)
  obtain ⟨s,z,d⟩ := few_large (invPower_pos big _) p u
  refine ⟨s,z,fun i hi => ?_⟩
  have q := (e.orthonormal.norm_eq_one i).le
  obtain ⟨T,b⟩ := a.boost_cut law q fix
  exact ⟨T,b,b.removed_other h (transverse_cont ν (temp_pos big) q M)
    (transverse_le ν _ q M) (d i hi)⟩

omit [DecidableEq (Rot F)] in
theorem boost_projected (big : 6000001 ≤ t) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (T : Submodule ℝ F) :
    meanSq (projected T (boosted t f)) ≤ power t 12880*meanSq (projected T f) := by
  have d := (meanSq_int (projected_cont T c) (projected_le T b)).const_mul (power t 12880)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) d
    (.of_forall fun g => ?_)).trans_eq (integral_const_mul _ _)
  rw [projected,boosted,radial,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (radial_pos (invPower_pos big _) _)),mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (inv_pos.mpr (radial_pos (invPower_pos big _) _)).le
    (boost_scale big _) 2).trans_eq (by rw [sq,power_mul])

omit [DecidableEq (Rot F)] in
theorem capped_total [Nontrivial F] (big : 6000001 ≤ t) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ g, cappedLoss t g (f g) ∂stdGaussian F) =
      power t 12880*(1-meanSq f)+meanSq (boosted t (fun g => offAxis g (f g))) := by
  have m := meanSq_int c b
  have n := meanSq_int (boost_cont big (offAxis_cont c)) (boost_le big _)
  have j : Integrable (fun g => 1-‖f g‖^2) (stdGaussian F) := (integrable_const (1:ℝ)).sub m
  unfold cappedLoss
  change (∫ g, power t 12880*(1-‖f g‖^2)+‖boosted t (fun g => offAxis g (f g)) g‖^2 ∂stdGaussian F) = _
  rw [integral_add (j.const_mul _) n,integral_const_mul,
    integral_sub (integrable_const (1:ℝ)) m,integral_const,probReal_univ,one_smul]
  rfl

theorem MedianCut.smooth_boost [Nontrivial F] (law : WeakLaw big k P ν)
    (p : ‖x‖ ≤ 1) (fix : correction e ν (temp t) M = M)
    (a : MedianCut big k P (boosted t (transverse ν (temp t) x M)) T) :
    SmoothField big k P (projected Tᗮ (boosted t (transverse ν (temp t) x M))) := by
  have b := boost_le big (transverse ν (temp t) x M)
  refine ⟨projected_cont _ (boost_cont big (transverse_cont ν (temp_pos big) p M)),
    projected_le _ b,fun g h => ?_,fun V hv g => ?_⟩
  · rw [projected,projected,← map_sub]
    exact (Tᗮ.norm_starProjection_apply_le _).trans (boost_transverse_move big ν p M g h)
  · refine (projected_rot (b g) (a.stable _ hv) (law.boost_rot p fix g hv)).trans ?_
    have l : 2 ≤ tower t 103 := le_trans (by norm_num) (tower_big big _ (by decide))
    linarith only [slack_grows big k (by decide : 103 < 104) l,
      slack_mono big k (by decide : 102 ≤ 103),slack_pos big k 102]

theorem capped_negligible (big : 6000001 ≤ t) {j : ℕ} (u : 12880+3 ≤ j) :
    power t 12880*invPower t j ≤ invPower t 3 := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,power_mul]
  exact power_mono big u

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Every remaining obstruction can be witnessed by one unit input. The radius budget, mixing assertions and cardinality constraints have already been accounted for. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def kept (ν : Law F) (t : ℕ) (x : F) (M : F ⊗[ℝ] F) (T : Submodule ℝ F) :=
  projected Tᗮ (boosted t (transverse ν (temp t) x M))

structure Selected (big : 6000001 ≤ t) (k : ℕ) (u : Finset A) (B : A → Rot F)
    (ν : Law F) (x : F) (M : F ⊗[ℝ] F) (T : Submodule ℝ F) : Prop where
  family : WeakFamily big k u B
  law : WeakLaw big k (relatives u B) ν
  unit : ‖x‖ = 1
  cut : MedianCut big k (relatives u B) (boosted t (transverse ν (temp t) x M)) T
  removed : meanSq (projected T (transverse ν (temp t) x M)) ≤ invPower t 12920
  smooth : SmoothField big k (relatives u B) (kept ν t x M T)
  loss : invPower t 2 < ∫ g, cappedLoss t g (fieldAt ν (temp t) x M g) ∂stdGaussian F

theorem WeakFamily.select [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (bad : ¬ FitsBasis t ν) :
    ∃ x M T, Selected big k u B ν x M T := by
  by_contra no
  apply bad
  intro e
  let : NeZero (finrank ℝ F) := ⟨(finrank_pos (R := ℝ) (M := F)).ne'⟩
  obtain ⟨M,fix⟩ := penalty_exists e ν (temp_pos big)
  obtain ⟨s,z,y⟩ := a.boost_inputs law fix
  rw [Fintype.card_fin] at z
  refine ⟨s,z,fun i hi => ?_⟩
  have p := e.orthonormal.norm_eq_one i
  obtain ⟨T,h,m⟩ := y i hi
  refine ⟨_,field_fit ν (temp_pos big) p.le M,le_of_not_gt fun l => ?_⟩
  exact no ⟨_,_,_,a,law,p,h,m,h.smooth_boost law p.le fix,l⟩

def SingleObstruction (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (A F : Type) (_ : Finite A) (_ : NormedAddCommGroup F)
    (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F) (_ : Nontrivial F)
    (_ : MeasurableSpace F) (_ : BorelSpace F) (_ : DecidableEq (Rot F))
    (k : ℕ) (u : Finset A) (B : A → Rot F) (ν : Law F) (x : F) (M : F ⊗[ℝ] F)
    (T : Submodule ℝ F), Selected big k u B ν x M T

theorem single_obstruction (p : MeanObstruction t) : SingleObstruction t := by
  obtain ⟨big,A,F,a,b,c,d,e,f,g,h,k,u,B,ν,family,law,bad⟩ := p
  obtain ⟨x,M,T,m⟩ := family.select law bad
  exact ⟨big,A,F,a,b,c,d,e,f,g,h,k,u,B,ν,x,M,T,m⟩

theorem from_single (h : ∀ᶠ t : ℕ in atTop, ¬ SingleObstruction t) :
    ∀ᶠ t : ℕ in atTop, ¬ RichDesignBlock t :=
  from_means (h.mono fun _ v r => v (single_obstruction r))

theorem single_necessary
    (bad : ∃ᶠ t : ℕ in atTop, RichDesignBlock t) :
    ∃ᶠ t : ℕ in atTop, SingleObstruction t :=
  fun h => bad (from_single h)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! On the complement of the median exception every directional second moment is within twice the spectral tolerance of the average there. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable {θ ε : ℝ}

omit [DecidableEq (Rot F)] in
theorem moment_project (Q : Submodule ℝ F) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    ⟪moment (projected Q f),dyad z⟫ = ⟪moment f,dyad (Q.starProjection z)⟫ := by
  rw [moment_eq (projected_cont Q c) (projected_le Q b),moment_eq c b]
  simp only [projected,inner_starProjection_left_eq_right]

def ScalarOn (Q : Submodule ℝ F) (f : F → F) (θ ε : ℝ) : Prop :=
  ∀ z : F, |⟪moment f,dyad z⟫-θ*‖Q.starProjection z‖^2| ≤ ε*‖Q.starProjection z‖^2

omit [DecidableEq (Rot F)] in
theorem MedianCut.is_scalar (a : MedianCut big k P f T)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    ∃ θ, ScalarOn Tᗮ (projected Tᗮ f) θ (tower t 4)⁻¹ := by
  obtain ⟨θ,h⟩ := a.scalar
  refine ⟨θ,fun z => ?_⟩
  rw [moment_project _ c b]
  let v := Tᗮ.starProjection z
  let D := Tᗮ.starProjection*(mat (moment f)-θ • 1)
  have a : |⟪D v,v⟫| ≤ (tower t 4)⁻¹*‖v‖^2 :=
    (norm_inner_le_norm (𝕜 := ℝ) (D v) v).trans ((mul_le_mul_of_nonneg_right
      (D.le_opNorm v) (norm_nonneg _)).trans (by
        rw [mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)))
  change |⟪Tᗮ.starProjection (mat (moment f) v-θ • v),v⟫| ≤ _ at a
  rw [inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (show v ∈ Tᗮ from Tᗮ.starProjection_apply_mem z),
    inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mat_inner] at a
  exact a

omit [DecidableEq (Rot F)] in
theorem projected_trace (Q : Submodule ℝ F) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    let e := stdOrthonormalBasis ℝ Q
    (∑ i, ⟪moment (projected Q f),dyad (e i : F)⟫) = meanSq (projected Q f) := by
  intro e
  have v (i) : Integrable (fun g => ⟪projected Q f g,(e i : F)⟫^2) (stdGaussian F) := by
    have u : ‖(e i : F)‖ ≤ 1 := (e.orthonormal.norm_eq_one i).le
    refine unit_integrable (c := 1) (((projected_cont Q c).inner
      continuous_const).pow 2).aestronglyMeasurable fun g => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((inner_estimate _ u).trans (projected_le Q b g))
  simp_rw [moment_eq (projected_cont Q c) (projected_le Q b)]
  rw [← integral_finsetSum univ (fun i _ => v i)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  exact (sum_congr rfl fun i _ => by rw [real_inner_comm]; rfl).trans
    (parseval_real e (Q.orthogonalProjectionOnto (f g)))

omit [DecidableEq (Rot F)] in
theorem ScalarOn.trace (h : ScalarOn Q (projected Q f) θ ε)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    |meanSq (projected Q f)-(finrank ℝ Q:ℝ)*θ| ≤ (finrank ℝ Q:ℝ)*ε := by
  let e := stdOrthonormalBasis ℝ Q
  have v (i) : |⟪moment (projected Q f),dyad (e i : F)⟫-θ| ≤ ε := by
    have w := h (e i)
    rwa [starProjection_eq_self_iff.mpr (e i).prop,norm_coe,e.orthonormal.norm_eq_one,
      one_pow,mul_one,mul_one] at w
  have u := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun i _ => v i)
  rw [sum_sub_distrib,show (∑ i, ⟪moment (projected Q f),dyad (e i : F)⟫) =
    meanSq (projected Q f) from projected_trace Q c b] at u
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using u

omit [BorelSpace F] [DecidableEq (Rot F)] in
theorem meanSq_le (b : ∀ g, ‖f g‖ ≤ 1) : meanSq f ≤ 1 := by
  have c : ‖(meanSq f : ℝ)‖ ≤ 1 :=
    integral_uniform fun g => (Real.norm_of_nonneg (sq_nonneg _)).le.trans
      (pow_le_one₀ (norm_nonneg _) (b g))
  exact (le_abs_self _).trans c

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The covariance bounds retain the lower bound in terms of the actual mean square. The upper bound and the Hilbert–Schmidt estimate hold unconditionally. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable {θ ε : ℝ}

omit [DecidableEq (Rot F)] in
theorem ScalarOn.center (h : ScalarOn Q (projected Q f) θ ε) (c : Continuous f)
    (b : ∀ g, ‖f g‖ ≤ 1) (r : 0 < dR Q) (z : F) :
    |⟪moment (projected Q f),dyad z⟫ - (meanSq (projected Q f)/dR Q)*‖Q.starProjection z‖^2|
      ≤ 2*ε*‖Q.starProjection z‖^2 := by
  have e := h.trace c b
  have m : |meanSq (projected Q f)/dR Q-θ| ≤ ε := by
    rw [show meanSq (projected Q f)/dR Q-θ = (meanSq (projected Q f)-dR Q*θ)/dR Q by field_simp,abs_div,abs_of_pos r,div_le_iff₀ r,mul_comm ε]
    exact e
  have u := mul_le_mul_of_nonneg_right m (sq_nonneg ‖Q.starProjection z‖)
  rw [← abs_of_nonneg (sq_nonneg ‖Q.starProjection z‖),← abs_mul,sub_mul] at u
  rw [abs_of_nonneg (sq_nonneg ‖Q.starProjection z‖)] at u
  exact (abs_sub_le _ (θ*‖Q.starProjection z‖^2) _).trans (by
    rw [abs_sub_comm (θ*_)]
    linarith only [u,h z])

omit [DecidableEq (Rot F)] in
theorem ScalarOn.bounds [Nontrivial F] (h : ScalarOn Q (projected Q f) θ ε)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (l : dR F ≤ 2*dR Q) (small : ε ≤ 1/dR F) (z : F) :
    ⟪moment (projected Q f),dyad z⟫ ≤ 4/dR F*‖z‖^2 ∧
    (meanSq (projected Q f)/dR F-2*ε)*‖Q.starProjection z‖^2 ≤
      ⟪moment (projected Q f),dyad z⟫ := by
  have p : 0 < dR F := dR_pos
  have r : 0 < dR Q := by linarith only [p,l]
  have e := abs_le.mp (h.center c b r z)
  have y : meanSq (projected Q f)/dR Q ≤ 2/dR F := by
    rw [div_le_div_iff₀ r p]
    exact (mul_le_of_le_one_left p.le (meanSq_le (projected_le Q b))).trans l
  have x : meanSq (projected Q f)/dR F ≤ meanSq (projected Q f)/dR Q :=
    div_le_div_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _) r
      (Nat.cast_le.mpr (Submodule.finrank_le _))
  have d := sq_nonneg ‖Q.starProjection z‖
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le z) _) (by positivity))
    have m : meanSq (projected Q f)/dR Q+2*ε ≤ 4/dR F := by
      rw [show 4/dR F = 2/dR F + 2*(1/dR F) by ring]
      exact add_le_add y (by gcongr)
    linarith only [e.2,mul_le_mul_of_nonneg_right m d]
  · linarith only [e.1,mul_le_mul_of_nonneg_right x d]

omit [DecidableEq (Rot F)] in
theorem moment_hs (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (p : 0 ≤ a)
    (h : ∀ z, ⟪moment f,dyad z⟫ ≤ a*‖z‖^2) : ‖moment f‖^2 ≤ a := by
  rw [← real_inner_self_eq_norm_sq]
  have v : ⟪moment f,moment f⟫ = ∫ g, ⟪dyad (f g),moment f⟫ ∂stdGaussian F :=
    inner_avg (dyad_int c b) _
  rw [v]
  refine (integral_mono ((dyad_int c b).inner_const (moment f)) (integrable_const a)
    (fun g => ?_)).trans_eq (by simp)
  change ⟪dyad (f g),moment f⟫ ≤ a
  refine (real_inner_comm (moment f) (dyad (f g))).le.trans ?_
  exact (h (f g)).trans (mul_le_of_le_one_right p (pow_le_one₀ (norm_nonneg _) (b g)))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Control the covariance for the single remaining input and state the two estimates that would rule it out. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

variable {θ ε : ℝ}

variable [Nontrivial F]

theorem Selected.axis (s : Selected big k u B ν x M T) (z : F) :
    ⟪moment (kept ν t x M T),dyad z⟫ ≤ 4/dR F*‖z‖^2 ∧
    (meanSq (kept ν t x M T)/dR F-2*(tower t 4)⁻¹)*‖Tᗮ.starProjection z‖^2 ≤
      ⟪moment (kept ν t x M T),dyad z⟫ := by
  have c := transverse_cont ν (temp_pos big) s.unit.le M
  have f := boost_cont big c
  have y := boost_le big (transverse ν (temp t) x M)
  obtain ⟨_,v⟩ := s.cut.is_scalar f y
  apply v.bounds f y _ _ z
  · have r := s.cut.rank
    have w := weak_space big s.family.rank
    have j := T.finrank_add_finrank_orthogonal
    unfold dR
    exact_mod_cast (show finrank ℝ F ≤ 2*finrank ℝ Tᗮ by omega)
  · rw [one_div]
    exact (inv_le_inv₀ (tower_pos _ _) dR_pos).mpr (weak_dim big s.family.dim _ (by decide))

theorem Selected.hs (s : Selected big k u B ν x M T) :
    ‖moment (kept ν t x M T)‖^2 ≤ 4/dR F :=
  moment_hs s.smooth.cont s.smooth.bound (div_nonneg (by norm_num) dR_pos.le) fun z => (s.axis z).1

omit [Nontrivial F] [DecidableEq (Rot F)] in
theorem meanSq_split (T : Submodule ℝ F) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    meanSq f = meanSq (projected T f) + meanSq (projected Tᗮ f) := by
  unfold meanSq
  rw [← integral_add (meanSq_int (projected_cont T c) (projected_le T b))
    (meanSq_int (projected_cont Tᗮ c) (projected_le Tᗮ b))]
  exact integral_congr_ae (.of_forall fun g => norm_sq_eq_add_norm_sq_starProjection (f g) T)

omit [DecidableEq (Rot F)] in
theorem loss_total (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ g, lossAt g (f g) ∂stdGaussian F) =
      1-meanSq f+meanSq (fun g => offAxis g (f g)) := by
  have m := meanSq_int c b
  have n := meanSq_int (offAxis_cont c) fun g => (offAxis_small _ _).trans (b g)
  have j : Integrable (fun g => 1-‖f g‖^2) (stdGaussian F) := (integrable_const (1:ℝ)).sub m
  unfold lossAt
  rw [integral_add j n,
    integral_sub (integrable_const (1:ℝ)) m,integral_const,probReal_univ,one_smul]
  rfl

theorem Selected.large (s : Selected big k u B ν x M T)
    (length : 1-meanSq (fieldAt ν (temp t) x M) ≤ invPower t 12888) :
    invPower t 3 < meanSq (kept ν t x M T) := by
  have l := s.loss
  rw [capped_total big (field_fit ν (temp_pos big) s.unit.le M).1
    (fun g => response_le ν _ _ _ s.unit.le)] at l
  let v := transverse ν (temp t) x M
  have c : Continuous v := transverse_cont ν (temp_pos big) s.unit.le M
  have b : ∀ g, ‖v g‖ ≤ 1 := transverse_le ν (temp t) s.unit.le M
  have a := meanSq_split T (boost_cont big c) (boost_le big v)
  change invPower t 2 < power t 12880*(1-meanSq _) + meanSq (boosted t v) at l
  have q := (boost_projected big c b T).trans
    ((mul_le_mul_of_nonneg_left s.removed (power_pos big _).le).trans (capped_negligible big (by decide)))
  have p := (mul_le_mul_of_nonneg_left length (power_pos big 12880).le).trans
    (capped_negligible big (by decide))
  change invPower t 3 < meanSq (projected Tᗮ (boosted t v))
  linarith only [a,l,q,p,invPower_gain big (by decide : 2 < 3) (by norm_num : (3:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Joint characteristic functions of linear combinations of real Gaussian vectors, with product measures on ordinary Cartesian products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

abbrev twins (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] :=
  (stdGaussian F).prod (stdGaussian F)

def phase (x : ℝ) : ℂ := Complex.exp (↑x*Complex.I)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem phase_one (z : F) : (∫ g, phase ⟪g,z⟫ ∂stdGaussian F) =
    Complex.exp (↑(-‖z‖^2/2:ℝ)) := by
  rw [show (∫ g, phase ⟪g,z⟫ ∂stdGaussian F) = charFun (stdGaussian F) z from rfl]
  simp [charFun_stdGaussian]

def charPair (μ : Measure (F × F)) (z w : F) :=
  ∫ p, phase (⟪p.1,z⟫+⟪p.2,w⟫) ∂μ

theorem charPair_map {p : Ω → F × F} (m : Measurable p) (z w : F) :
    charPair (μ.map p) z w =
      ∫ i, phase (⟪(p i).1,z⟫+⟪(p i).2,w⟫) ∂μ := by
  exact integral_map m.aemeasurable
    (phase_cont.comp (by fun_prop : Continuous (fun j : F × F =>
      ⟪j.1,z⟫+⟪j.2,w⟫))).aestronglyMeasurable

theorem charPair_ext {ρ σ : Measure (F × F)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ∀ z w, charPair ρ z w = charPair σ z w) : ρ = σ := by
  apply (MeasurableEquiv.toLp 2 (F × F)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply,charFun_apply,integral_map_equiv,integral_map_equiv]
  simp_rw [WithLp.prod_inner_apply]
  exact h _ _

theorem charPair_twins (z w : F) :
    charPair (twins F) z w = Complex.exp (↑(-((‖z‖^2+‖w‖^2)/2):ℝ)) := by
  unfold charPair twins
  simp_rw [phase_add]
  rw [integral_prod_mul (fun g => phase ⟪g,z⟫) (fun h => phase ⟪h,w⟫),
    phase_one,phase_one,← Complex.exp_add,← Complex.ofReal_add]
  congr 2
  ring

def linearPair (a b c d : ℝ) (p : F × F) :=
  (a • p.1 + b • p.2, c • p.1 + d • p.2)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem linearPair_cont : Continuous (linearPair (F := F) a b c d) := by
  unfold linearPair
  fun_prop

theorem charPair_linear (a b c d : ℝ) (z w : F) :
    charPair ((twins F).map (linearPair a b c d)) z w =
      charPair (twins F) (a • z+c • w) (b • z+d • w) := by
  rw [charPair_map linearPair_cont.measurable]
  refine integral_congr_ae (.of_forall fun i => ?_)
  simp only [linearPair,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  congr 1
  ring

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem two_norms (a b c d : ℝ) (z w : F) :
    ‖a • z+c • w‖^2+‖b • z+d • w‖^2 =
      (a^2+b^2)*‖z‖^2+(c^2+d^2)*‖w‖^2+2*(a*c+b*d)*⟪z,w⟫ := by
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem gaussian_rot (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (u : a^2+b^2 = 1) (v : c^2+d^2 = 1) (o : a*c+b*d = 0) :
    (twins F).map (linearPair a b c d) = twins F := by
  refine charPair_ext fun z w => ?_
  rw [charPair_linear,charPair_twins,charPair_twins,two_norms,u,v,o]
  simp

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Scaling, adding and rotating independent standard vectors, with integral change of variables at measurable maps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {Δ : Type} [MeasurableSpace Δ] {ρ : Measure Δ} {X : Ω → Δ} {f : Δ → E}

omit [NormedSpace ℝ E] in
theorem pull_int (h : MeasurePreserving X μ ρ) (b : Integrable f ρ) :
    Integrable (fun g => f (X g)) μ :=
  h.integrable_comp_of_integrable b

theorem pull_avg (h : MeasurePreserving X μ ρ) (b : Integrable f ρ) :
    (∫ g, f (X g) ∂μ) = ∫ g, f g ∂ρ := by
  have v := b.aestronglyMeasurable
  rw [← h.map_eq] at v
  exact (integral_map h.measurable.aemeasurable v).symm.trans (by rw [h.map_eq])

theorem pull_cont [TopologicalSpace Δ] [SecondCountableTopology Δ] [OpensMeasurableSpace Δ] (h : MeasurePreserving X μ ρ)
    (b : Continuous f) : (∫ g, f (X g) ∂μ) = ∫ g, f g ∂ρ := by
  exact (integral_map h.measurable.aemeasurable b.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

omit [BorelSpace F] in
theorem twins_fst : MeasurePreserving Prod.fst (twins F) (stdGaussian F) := by
  refine ⟨measurable_fst,?_⟩
  simp [twins,Measure.map_fst_prod]

omit [BorelSpace F] in
theorem twins_snd : MeasurePreserving Prod.snd (twins F) (stdGaussian F) := by
  refine ⟨measurable_snd,?_⟩
  simp [twins,Measure.map_snd_prod]

def mixGauss (a b : ℝ) (p : F × F) := a • p.1+b • p.2

omit [FiniteDimensional ℝ F] [BorelSpace F] [MeasurableSpace F] in
theorem mix_cont : Continuous (mixGauss (F := F) a b) := by unfold mixGauss; fun_prop

theorem mix_law (h : a^2+b^2 = 1) :
    MeasurePreserving (mixGauss a b) (twins F) (stdGaussian F) := by
  have y : MeasurePreserving (linearPair a b (-b) a) (twins F) (twins F) :=
    ⟨linearPair_cont.measurable,gaussian_rot F h (by linarith only [h]) (by ring)⟩
  exact twins_fst.comp y

theorem scaled_law (e : a^2+b^2 = r^2) (p : 0 < r) :
    (twins F).map (mixGauss a b) = (stdGaussian F).map (fun x => r • x) := by
  have w : (a/r)^2+(b/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,e,div_self (by positivity)]
  rw [← (mix_law (F := F) w).map_eq,Measure.map_map (by fun_prop) mix_cont.measurable]
  congr 1
  funext u
  rw [Function.comp_apply,mixGauss,mixGauss,smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']

theorem scaled_avg (e : a^2+b^2 = r^2) (p : 0 < r) {f : F → E} (c : Continuous f) :
    (∫ g, f (mixGauss a b g) ∂twins F) = ∫ g, f (r • g) ∂stdGaussian F := by
  rw [← integral_map mix_cont.measurable.aemeasurable c.aestronglyMeasurable,scaled_law e p,
    integral_map (Measurable.aemeasurable (by fun_prop)) c.aestronglyMeasurable]

omit [NormedSpace ℝ E] in
theorem scaled_int (e : a^2+b^2 = r^2) (p : 0 < r) {f : F → E} (c : Continuous f)
    (m : Integrable (fun g => f (r • g)) (stdGaussian F)) :
    Integrable (fun g => f (mixGauss a b g)) (twins F) := by
  refine Integrable.comp_measurable ?_ mix_cont.measurable
  rw [scaled_law e p]
  exact (integrable_map_measure c.aestronglyMeasurable
    (Measurable.aemeasurable (by fun_prop))).mpr m

theorem add_law (s : ℝ) {f : F → E} (c : Continuous f) :
    (∫ g, f (g.1+s • g.2) ∂twins F) = ∫ g, f (√(1+s^2) • g) ∂stdGaussian F := by
  have h : (1:ℝ)^2+s^2 = (√(1+s^2))^2 := by rw [one_pow,Real.sq_sqrt (by positivity)]
  simpa only [mixGauss,one_smul] using scaled_avg h (by positivity) c

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Products of linear forms of a real standard vector, through degree four. The fourth moment computation uses only the sum and difference of two independent copies. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def twoCoord (x y g : F) := ⟪x,g⟫*⟪y,g⟫
def fourCoord (x y z w g : F) := twoCoord x y g*twoCoord z w g

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem twoCoord_le (x y g : F) : ‖twoCoord x y g‖ ≤ ‖x‖*‖y‖*‖g‖^2 := by
  rw [twoCoord,norm_mul]
  exact (mul_le_mul (norm_inner_le_norm (𝕜 := ℝ) x g) (norm_inner_le_norm (𝕜 := ℝ) y g)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem fourCoord_cont : Continuous (fourCoord x y z w) := by
  unfold fourCoord twoCoord
  fun_prop

theorem twoCoord_int (x y : F) : Integrable (twoCoord x y) (stdGaussian F) :=
  ((gaussPow 2).const_mul (‖x‖*‖y‖)).mono' (by unfold twoCoord; fun_prop)
    (.of_forall fun g => twoCoord_le x y g)

theorem fourCoord_int (x y z w : F) : Integrable (fourCoord x y z w) (stdGaussian F) := by
  refine ((gaussPow 4).const_mul (‖x‖*‖y‖*‖z‖*‖w‖)).mono'
    fourCoord_cont.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [fourCoord,norm_mul]
  exact (mul_le_mul (twoCoord_le x y g) (twoCoord_le z w g) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem fourCoord_smul (x y z w g : F) (a : ℝ) :
    fourCoord x y z w (a • g) = a^4*fourCoord x y z w g := by
  simp only [fourCoord,twoCoord,real_inner_smul_right]
  ring

theorem fourCoord_add (x y z w : F) (h : s^2 = 1) :
    (∫ p, fourCoord x y z w (p.1+s • p.2) ∂twins F) =
      4*∫ g, fourCoord x y z w g ∂stdGaussian F := by
  rw [add_law s fourCoord_cont,h]
  simp_rw [fourCoord_smul,integral_const_mul]
  rw [show √(1+1:ℝ)^4 = 4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,
    Real.sq_sqrt (by norm_num)]; norm_num]

theorem fourCoord_add_int (x y z w : F) (s : ℝ) :
    Integrable (fun p => fourCoord x y z w (p.1+s • p.2)) (twins F) := by
  have h : (1:ℝ)^2+s^2 = (√(1+s^2))^2 := by rw [one_pow,Real.sq_sqrt (by positivity)]
  have j := (fourCoord_int x y z w).const_mul (√(1+s^2)^4)
  have u : Integrable (fun g => fourCoord x y z w (√(1+s^2) • g)) (stdGaussian F) := by
    simp_rw [fourCoord_smul]
    exact j
  simpa only [mixGauss,one_smul] using scaled_int h (by positivity) fourCoord_cont u

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
