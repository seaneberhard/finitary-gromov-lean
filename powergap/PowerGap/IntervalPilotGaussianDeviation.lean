/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotOneInput
public import PowerGap.PilotPrelude

/-! On the complement of the median exception every directional second moment is within twice the spectral tolerance of the average there. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The covariance bounds retain the lower bound in terms of the actual mean square. The upper bound and the Hilbert–Schmidt estimate hold unconditionally. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control the covariance for the single remaining input and state the two estimates that would rule it out. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Joint characteristic functions of linear combinations of real Gaussian vectors, with product measures on ordinary Cartesian products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Scaling, adding and rotating independent standard vectors, with integral change of variables at measurable maps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Products of linear forms of a real standard vector, through degree four. The fourth moment computation uses only the sum and difference of two independent copies. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The exact fourth moment of four real linear forms by expanding the polarized sum and difference. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

omit [NormedSpace ℝ E] in
theorem int_add {f g : Ω → E} (a : Integrable f μ) (b : Integrable g μ) :
    Integrable (fun x => f x+g x) μ := a.add b

omit [NormedSpace ℝ E] in
theorem int_sub {f g : Ω → E} (a : Integrable f μ) (b : Integrable g μ) :
    Integrable (fun x => f x-g x) μ := a.sub b

def twoTwo (x y z w : F) (p : F × F) := twoCoord x y p.1*twoCoord z w p.2

theorem twoTwo_int (x y z w : F) : Integrable (twoTwo x y z w) (twins F) :=
  (twoCoord_int x y).mul_prod (twoCoord_int z w)

theorem twoTwo_avg (x y z w : F) :
    (∫ p, twoTwo x y z w p ∂twins F) = ⟪x,y⟫*⟪z,w⟫ :=
  (integral_prod_mul (twoCoord x y) (twoCoord z w)).trans
    (congrArg₂ (· * ·) (gauss_pair x y) (gauss_pair z w))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem fourCoord_expand (x y z w : F) (p : F × F) :
    fourCoord x y z w (p.1+(1:ℝ) • p.2) + fourCoord x y z w (p.1+(-1:ℝ) • p.2) =
      2*(fourCoord x y z w p.1+fourCoord x y z w p.2 +
        (twoTwo x y z w p + twoTwo z w x y p) + (twoTwo x z y w p + twoTwo y w x z p) +
        (twoTwo x w y z p + twoTwo y z x w p)) := by
  simp only [fourCoord,twoTwo,twoCoord,inner_add_right,real_inner_smul_right]
  ring

theorem wick4 (x y z w : F) :
    (∫ g, fourCoord x y z w g ∂stdGaussian F) =
      ⟪x,y⟫*⟪z,w⟫+⟪x,z⟫*⟪y,w⟫+⟪x,w⟫*⟪y,z⟫ := by
  have t := integral_congr_ae (μ := twins F)
    (.of_forall fun p => fourCoord_expand x y z w p)
  have m := fourCoord_int x y z w
  have u := pull_int twins_fst m
  have v := pull_int twins_snd m
  have l (x y z w : F) : Integrable (fun p => twoTwo x y z w p + twoTwo z w x y p)
      (twins F) := (twoTwo_int x y z w).add (twoTwo_int z w x y)
  have a : Integrable (fun p => fourCoord x y z w p.1+fourCoord x y z w p.2)
      (twins F) := u.add v
  have b := l x y z w
  have c := l x z y w
  have d := l x w y z
  have ab := int_add a b
  have abc := int_add ab c
  rw [integral_add (fourCoord_add_int _ _ _ _ _) (fourCoord_add_int _ _ _ _ _),
    fourCoord_add _ _ _ _ (by norm_num),fourCoord_add _ _ _ _ (by norm_num),
    integral_const_mul,integral_add abc d,integral_add ab c,integral_add a b,
    integral_add u v,pull_avg twins_fst m,pull_avg twins_snd m,
    integral_add (twoTwo_int _ _ _ _) (twoTwo_int _ _ _ _),
    integral_add (twoTwo_int _ _ _ _) (twoTwo_int _ _ _ _),
    integral_add (twoTwo_int _ _ _ _) (twoTwo_int _ _ _ _)] at t
  simp_rw [twoTwo_avg] at t
  linarith only [t]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first absolute Gaussian moment bounds the squared length of every vector of norm at most two. These rough constants suffice for the exponential tilt. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem gauss_four_eq (x : F) : (∫ g, ⟪x,g⟫^4 ∂stdGaussian F) = 3*‖x‖^4 := by
  simp_rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq]
  refine (wick4 x x x x).trans ?_
  rw [real_inner_self_eq_norm_sq]
  ring

theorem gauss_four_int (x : F) : Integrable (fun g => ⟪x,g⟫^4) (stdGaussian F) := by
  simp_rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq]
  exact fourCoord_int x x x x

theorem gauss_linear_int (x : F) : Integrable (fun g => ⟪x,g⟫) (stdGaussian F) :=
  IsGaussian.integrable_id.const_inner x

theorem gauss_linear (x : F) : (∫ g, ⟪x,g⟫ ∂stdGaussian F) = 0 := by
  change (∫ g, ⟪x,id g⟫ ∂stdGaussian F) = 0
  rw [integral_inner IsGaussian.integrable_id]
  simp only [id_eq,integral_id_stdGaussian,inner_zero_right]

theorem gauss_abs_int (x : F) : Integrable (fun g => |⟪x,g⟫|) (stdGaussian F) :=
  (gauss_linear_int x).abs

theorem absolute_lower_scalar (a : ℝ) : 16*a^2 ≤ 64*|a|+a^4 := by
  rcases le_total |a| 4 with h|h
  · have j := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    rw [← sq,sq_abs] at j
    linarith only [j,sq_nonneg (a^2)]
  · have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h 2
    rw [sq_abs] at v
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg a),abs_nonneg a]

theorem gauss_abs (hx : ‖x‖ ≤ 2) :
    ‖x‖^2 ≤ 16 * ∫ g, |⟪x,g⟫| ∂stdGaussian F := by
  have a := (gauss_coord_int x).const_mul 16
  have b := (gauss_abs_int x).const_mul 64
  have c := gauss_four_int x
  have u := integral_mono a (int_add b c) fun g => absolute_lower_scalar ⟪x,g⟫
  rw [integral_add b c,integral_const_mul,integral_const_mul,gauss_sq,gauss_four_eq] at u
  linarith only [u,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg ‖x‖)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control of the mean absolute deviation under a finite exponential tilt from a one-sided increase of the log partition function. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

theorem positive_exp_le (x : ℝ) :
    exp ((1/2)*(|x|+x)) ≤ exp x+1 := by
  rcases le_total 0 x with u|u
  · rw [abs_of_nonneg u,show (1:ℝ)/2*(x+x) = x by ring]
    exact le_add_of_nonneg_right zero_le_one
  · rw [abs_of_nonpos u,neg_add_cancel,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem deviation_mean (ν : Law F) (h : ν.mean W = 0)
    (m : ν.mean (fun V => exp (W V)) = exp a) :
    ν.mean (fun V => |W V|) ≤ 2*(a+1) := by
  have y := (exp_mean ν W).trans_eq m
  rw [h,Real.exp_zero] at y
  have w := exp_mean ν (fun V => (1/2)*(|W V|+W V))
  have u := mean_mono ν fun V => positive_exp_le (W V)
  rw [ν.mean_add,m,ν.mean_const] at u
  rw [ν.factor,ν.mean_add,h,add_zero] at w
  have z : exp a+1 ≤ exp (a+1) := by
    rw [Real.exp_add]
    linarith only [y,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos a).le]
  linarith only [Real.exp_le_exp.mp (w.trans (u.trans z))]

theorem gibbs_deviation (ν : Law F) (W Z : Rot F → ℝ) (a : ℝ)
    (ha : (gibbs ν W).mean (fun V => Z V-W V) = a) :
    (gibbs ν W).mean (fun V => |Z V-W V-a|) ≤ 2*(logSum ν Z-logSum ν W-a+1) := by
  let μ := gibbs ν W
  apply deviation_mean (W := fun V => Z V-W V-a)
  · rw [mean_sub,ha,Law.mean_const,sub_self]
  · have y (V : Rot F) : exp (Z V-W V-a) = (exp a)⁻¹*exp (Z V-W V) := by
      rw [Real.exp_sub,div_eq_inv_mul]
    simp_rw [y]
    rw [Law.factor,gibbs_exp,Real.exp_sub _ a,div_eq_inv_mul]

theorem shift_weight (L : ℝ) (x g h : F) (M : F ⊗[ℝ] F) (s : ℝ) (V : Rot F) :
    utility L x (g+s • h) M V-utility L x g M V = L*s*⟪V x,h⟫ := by
  rw [utility,utility,inner_add_right,real_inner_smul_right]
  ring

theorem response_deviation (ν : Law F) (lp : 0 < L) (sp : 0 ≤ s) (M : F ⊗[ℝ] F)
    (x g h : F) :
    L*s*(posterior ν L x g M).mean (fun V => |⟪V x-response ν L x M g,h⟫|) ≤
      2*(L*potential ν L x M (g+s • h)-L*potential ν L x M g-
        L*s*⟪response ν L x M g,h⟫+1) := by
  have u := gibbs_deviation ν (utility L x g M) (utility L x (g+s • h) M)
    (L*s*⟪response ν L x M g,h⟫) (by
      simp_rw [shift_weight]
      rw [Law.factor,← Law.mean_inner]
      rfl)
  simp_rw [shift_weight,← mul_sub,← inner_sub_left,abs_mul (L*s),abs_of_nonneg (mul_nonneg lp.le sp)] at u
  rw [Law.factor] at u
  rw [potential,potential,mul_div_cancel₀ _ lp.ne',mul_div_cancel₀ _ lp.ne']
  exact u

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Gaussian integration of the absolute deviation. The inner integral is a finite weighted average, with no differentiation or regularization. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def spreadAt (ν : Law F) (x h : F) :=
  ν.mean fun V => |⟪V x-bary ν x,h⟫|

theorem spreadAt_int (ν : Law F) (x : F) :
    Integrable (spreadAt ν x) (stdGaussian F) := by
  unfold spreadAt Law.mean
  exact integrable_finsetSum _ (fun i _ => (gauss_abs_int _).const_mul (ν.mass i))

theorem spreadAt_avg (ν : Law F) (hx : ‖x‖ = 1) :
    1-‖bary ν x‖^2 ≤ 16*∫ h, spreadAt ν x h ∂stdGaussian F := by
  have u : (∫ h, spreadAt ν x h ∂stdGaussian F) =
      ν.mean fun V => ∫ h, |⟪V x-bary ν x,h⟫| ∂stdGaussian F := by
    simp only [spreadAt,Law.mean,smul_eq_mul]
    rw [integral_finsetSum _ (fun i _ => (gauss_abs_int _).const_mul (ν.mass i))]
    simp only [integral_const_mul]
  rw [u,← ν.factor]
  have q (V : Rot F) : ‖V x-bary ν x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [V.norm_map,hx]; linarith only [bary_le ν hx.le])
  refine le_trans ?_ (mean_mono ν fun V => gauss_abs (q V))
  rw [bary_change,real_inner_self_eq_norm_sq,hx]
  linarith

theorem one_shift_int (ν : Law F) (lp : 0 < L) (hx : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (s : ℝ) (g : F) :
    Integrable (fun h => potential ν L x M (g+s • h)) (stdGaussian F) := by
  have d := potential_cont ν lp hx M
  refine ((gaussNorm.const_mul |s|).add (integrable_const |potential ν L x M g|)).mono'
    (by fun_prop) (.of_forall fun h => ?_)
  have w := potential_move ν lp hx M (g+s • h) g
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at w
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans w)

theorem first_deficit (ν : Law F) (lp : 0 < L) (hx : ‖x‖ = 1) (M : F ⊗[ℝ] F)
    (sp : 0 ≤ s) (g : F) :
    L*s*(1-‖response ν L x M g‖^2) ≤
      32*(L*((∫ h, potential ν L x M (g+s • h) ∂stdGaussian F)-potential ν L x M g)+1) := by
  let m := posterior ν L x g M
  have a := (one_shift_int ν lp hx.le M s g).const_mul L
  have b := integrable_const (μ := stdGaussian F) (L*potential ν L x M g)
  have c := (gauss_linear_int (response ν L x M g)).const_mul (L*s)
  have d := integrable_const (μ := stdGaussian F) (1:ℝ)
  have u := integral_mono ((spreadAt_int m x).const_mul (L*s))
    ((int_add (int_sub (int_sub a b) c) d).const_mul 2)
    (response_deviation ν lp sp M x g)
  rw [integral_const_mul,integral_const_mul,integral_add (int_sub (int_sub a b) c) d,
    integral_sub (int_sub a b) c,integral_sub a b,integral_const_mul,integral_const_mul,
    integral_const_mul,gauss_linear,integral_const,integral_const,probReal_univ,one_smul,one_smul] at u
  have e : 1-‖response ν L x M g‖^2 ≤ 16*∫ h, spreadAt m x h ∂stdGaussian F :=
    spreadAt_avg m hx
  linarith only [u,mul_le_mul_of_nonneg_left e (mul_nonneg lp.le sp)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
