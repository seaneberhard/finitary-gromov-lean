/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Topology.MetricSpace.Contracting
public import PowerGap.IntervalPilotCappedLoss
public import PowerGap.PilotPrelude

/-! A mean-loss criterion implying the conditional exponent. The criterion only asks for continuous orbit means under distributions on the specified finite support. -/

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

variable [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F] [BorelSpace F]

variable [DecidableEq (Rot F)] {I : Type} [Finite I] {u : Finset I} {B : I → Rot F}

def FitsOrbit (ν : Law F) (x : F) (f : F → F) : Prop :=
  Continuous f ∧ ∀ g, ∃ μ : Law F, μ.atoms ⊆ ν.atoms ∧ f g = bary μ x

def FitsBasis (t : ℕ) (ν : Law F) : Prop :=
  ∀ b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F, ∃ (M : Finset (Fin (finrank ℝ F))),
    (M.card:ℝ) ≤ dR F*(1/16) ∧ ∀ i ∉ M, ∃ f : F → F,
      FitsOrbit ν (b i) f ∧ (∫ g, cappedLoss t g (f g) ∂stdGaussian F) ≤ invPower t 2

theorem FitsBasis.disperses (r : t^293598 ≤ finrank ℝ F) (h : WeakLaw big k P ν)
    (a : FitsBasis t ν) : BasisDisperses big k P := by
  intro b
  obtain ⟨M,z,d⟩ := a b
  refine ⟨M,z,fun i hi => ?_⟩
  obtain ⟨f,⟨hf,c⟩,m⟩ := d i hi
  exact (capped_reach r (b.orthonormal.norm_eq_one i) h f hf c m).disperses

def MeanObstruction (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I F : Type) (_ : Finite I) (_ : NormedAddCommGroup F)
    (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F) (_ : Nontrivial F)
    (_ : MeasurableSpace F) (_ : BorelSpace F) (_ : DecidableEq (Rot F))
    (k : ℕ) (u : Finset I) (B : I → Rot F) (ν : Law F),
    WeakFamily big k u B ∧ WeakLaw big k (relatives u B) ν ∧ ¬ FitsBasis t ν

theorem mean_obstruction (p : WeakObstruction t) : MeanObstruction t := by
  obtain ⟨big,I,F,a,b,c,d,e,k,u,B,h,z⟩ := p
  let := weak_nontrivial big h.rank
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  obtain ⟨ν,w⟩ := h.make_law
  exact ⟨big,I,F,a,b,c,d,inferInstance,inferInstance,inferInstance,e,k,u,B,ν,h,w,
    fun fit => z (fit.disperses h.rank w)⟩

theorem from_means (h : ∀ᶠ t : ℕ in atTop, ¬ MeanObstruction t) :
    ∀ᶠ t : ℕ in atTop, ¬ RichDesignBlock t :=
  from_weak (h.mono fun _ v r => v (mean_obstruction r))

theorem mean_necessary
    (bad : ∃ᶠ t : ℕ in atTop, RichDesignBlock t) :
    ∃ᶠ t : ℕ in atTop, MeanObstruction t :=
  fun h => bad (from_means h)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Finite exponential reweighting of rotation laws. The support is unchanged, and the log normalizer is a scalar potential for every tilted mean. -/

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

theorem atom_positive (ν : Law F) : ∃ i ∈ ν.atoms, 0 < ν.mass i := by
  obtain ⟨i,m,e⟩ := exists_ne_zero_of_sum_ne_zero (ν.total.trans_ne one_ne_zero)
  exact ⟨i,m,lt_of_le_of_ne (ν.pos _ m) (Ne.symm e)⟩

theorem positive_mean (ν : Law F) (pos : ∀ V, 0 < W V) : 0 < ν.mean W := by
  obtain ⟨i,h,m⟩ := atom_positive ν
  exact sum_pos' (fun j b => mul_nonneg (ν.pos j b) (pos _).le)
    ⟨i,h,mul_pos m (pos i.2)⟩

def logSum (ν : Law F) (W : Rot F → ℝ) := log (ν.mean (fun U => exp (W U)))

theorem exp_logSum (ν : Law F) (W : Rot F → ℝ) :
    exp (logSum ν W) = ν.mean (fun U => exp (W U)) :=
  Real.exp_log (positive_mean ν (fun U => exp_pos (W U)))

def gibbs (ν : Law F) (W : Rot F → ℝ) : Law F where
  atoms := ν.atoms
  mass := fun i => ν.mass i * exp (W i.2-logSum ν W)
  pos := fun i hi => mul_nonneg (ν.pos i hi) (exp_pos _).le
  total := by
    simp_rw [Real.exp_sub,← mul_div_assoc]
    rw [← sum_div,exp_logSum]
    exact div_self (positive_mean ν (fun U => exp_pos (W U))).ne'

theorem gibbs_mean (ν : Law F) (W : Rot F → ℝ) (p : Rot F → E) :
    (gibbs ν W).mean p = ν.tilt (fun U => exp (W U)) p := by
  unfold Law.tilt Law.mean
  rw [smul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [gibbs,smul_smul,Real.exp_sub,exp_logSum]
  congr 1
  simp only [Law.mean,smul_eq_mul,div_eq_mul_inv]
  ring

theorem gibbs_exp (ν : Law F) (W Z : Rot F → ℝ) :
    (gibbs ν W).mean (fun U => exp (Z U-W U)) = exp (logSum ν Z-logSum ν W) := by
  rw [Real.exp_sub,exp_logSum ν Z]
  unfold Law.mean
  rw [sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  change ν.mass i * exp (W i.2-logSum ν W) * exp (Z i.2-W i.2) = ν.mass i * exp _ / _
  rw [mul_assoc,← Real.exp_add,show W i.2-logSum ν W + (Z i.2-W i.2) =
    Z i.2-logSum ν W by ring,Real.exp_sub,← mul_div_assoc]

theorem gibbs_zero (ν : Law F) : gibbs ν (fun _ => 0) = ν := by
  have e : logSum ν (fun _ => 0) = 0 := by rw [logSum,Real.exp_zero,ν.mean_const,Real.log_one]
  cases ν
  simp only [gibbs,e,sub_zero,Real.exp_zero,mul_one]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Convex tangent and monotonicity inequalities for the finite tilt, without differentiating an integral. -/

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

theorem mean_mono (ν : Law F) (le : ∀ V, W V ≤ Z V) : ν.mean W ≤ ν.mean Z :=
  sum_le_sum fun _ h => mul_le_mul_of_nonneg_left (le _) (ν.pos _ h)

theorem mean_sub (ν : Law F) (W Z : Rot F → ℝ) :
    ν.mean (fun V => W V-Z V) = ν.mean W-ν.mean Z := by
  simp only [Law.mean,smul_sub,sum_sub_distrib]

theorem mean_neg (ν : Law F) (W : Rot F → ℝ) :
    ν.mean (fun V => -W V) = -ν.mean W := by
  simp only [Law.mean,smul_neg,sum_neg_distrib]

theorem exp_mean (ν : Law F) (W : Rot F → ℝ) :
    exp (ν.mean W) ≤ ν.mean (fun V => exp (W V)) := by
  have h := mean_mono ν (fun V => Real.add_one_le_exp (W V-ν.mean W))
  rw [ν.mean_add,mean_sub,ν.mean_const,ν.mean_const,sub_self,zero_add] at h
  have e : (fun V => exp (W V-ν.mean W)) =
      (fun V => (exp (ν.mean W))⁻¹*exp (W V)) := by
    funext V
    rw [Real.exp_sub,div_eq_inv_mul]
  rw [e,ν.factor,le_inv_mul_iff₀ (Real.exp_pos _),mul_one] at h
  exact h

theorem logSum_base (ν : Law F) (W : Rot F → ℝ) : ν.mean W ≤ logSum ν W := by
  rw [← Real.exp_le_exp,exp_logSum]
  exact exp_mean _ _

theorem logSum_tangent (ν : Law F) (W Z : Rot F → ℝ) :
    (gibbs ν W).mean (fun V => Z V-W V) ≤ logSum ν Z-logSum ν W := by
  rw [← Real.exp_le_exp,← gibbs_exp]
  exact exp_mean _ _

theorem tilt_mono (ν : Law F) (W Z : Rot F → ℝ) :
    (gibbs ν W).mean (fun V => Z V-W V) ≤ (gibbs ν Z).mean (fun V => Z V-W V) := by
  refine (logSum_tangent ν W Z).trans ?_
  have h := logSum_tangent ν Z W
  rw [mean_sub] at h ⊢
  linarith only [h]

theorem tilt_gain (ν : Law F) (W : Rot F → ℝ) : ν.mean W ≤ (gibbs ν W).mean W := by
  simpa only [gibbs_zero,sub_zero] using tilt_mono ν (fun _ => 0) W

theorem logSum_move (ν : Law F) (le : ∀ V, |Z V-W V| ≤ δ) :
    |logSum ν Z-logSum ν W| ≤ δ := by
  have h := logSum_tangent ν W Z
  have e := logSum_tangent ν Z W
  have a := (gibbs ν W).le_mean (f := fun V => Z V-W V)
    (fun V => (abs_le.mp (le V)).1)
  have b := (gibbs ν Z).le_mean (f := fun V => W V-Z V)
    (c := -δ) (fun V => by linarith only [(abs_le.mp (le V)).2])
  exact abs_le.mpr ⟨a.trans h,by linarith only [b,e]⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First and second moments use the same finite weights. A dyad is the Hilbert tensor corresponding to the unnormalized rank-one covariance. -/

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

def dyad (x : F) := x ⊗ₜ[ℝ] x

theorem dyad_inner (x y : F) : ⟪dyad x,dyad y⟫ = ⟪x,y⟫^2 := by
  rw [dyad,dyad,inner_tmul,sq]

theorem dyad_norm (x : F) : ‖dyad x‖ = ‖x‖^2 := by rw [dyad,norm_tmul,sq]

theorem dyad_le (p : ‖x‖ ≤ 1) : ‖dyad x‖ ≤ 1 := by
  rw [dyad_norm]
  exact pow_le_one₀ (norm_nonneg _) p

theorem dyad_sub (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) : ‖dyad x-dyad y‖ ≤ 2*‖x-y‖ := by
  have h : dyad x-dyad y = (x-y) ⊗ₜ[ℝ] x+y ⊗ₜ[ℝ] (x-y) := by
    rw [dyad,dyad,sub_tmul,tmul_sub]
    abel
  rw [h,two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_tmul,norm_tmul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) p)
    (mul_le_of_le_one_left (norm_nonneg _) q)

variable [FiniteDimensional ℝ F]

theorem dyad_rot (V : Rot F) (x : F) : dyad (V x) = adRot V (dyad x) := by
  change _ = congrIsometry V V (x ⊗ₜ[ℝ] x)
  rw [congrIsometry_apply,congr_tmul]
  rfl

def second (ν : Law F) (x : F) := ν.mean (fun V => dyad (V x))

omit [FiniteDimensional ℝ F] in
theorem second_le (ν : Law F) (p : ‖x‖ ≤ 1) : ‖second ν x‖ ≤ 1 :=
  mean_norm _ fun V => dyad_le ((V.norm_map _).le.trans p)

theorem dyad_id (x : F) : ⟪dyad x,vec (1 : F →L[ℝ] F)⟫ = ‖x‖^2 := by
  refine (real_inner_comm (vec (1 : F →L[ℝ] F)) (dyad x)).trans ?_
  rw [dyad,← mat_inner,mat_vec]
  exact real_inner_self_eq_norm_sq _

theorem second_id (ν : Law F) (x : F) : ⟪second ν x,vec (1 : F →L[ℝ] F)⟫ = ‖x‖^2 := by
  rw [second,ν.mean_inner]
  simp only [dyad_id,LinearIsometryEquiv.norm_map,Law.mean_const]

omit [FiniteDimensional ℝ F] in
theorem second_test (ν : Law F) (x z : F) :
    ⟪second ν x,dyad z⟫ = ν.mean (fun V => ⟪V x,z⟫^2) := by
  rw [second,ν.mean_inner]
  simp only [dyad_inner]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A global Lipschitz estimate for arbitrary bounded vector observables under changes of the log weights. No positive lower bound on individual masses is needed. -/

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

theorem exp_sub_upper (a b : ℝ) : exp a-exp b ≤ exp a*|a-b| := by
  have x := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,add_sub_cancel] at x
  linarith only [x,mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (Real.exp_pos a).le]

theorem exp_change (le : |a-b| ≤ δ) : |exp a-exp b| ≤ (exp a+exp b)*δ := by
  have l : 0 ≤ δ := (abs_nonneg _).trans le
  have p := (exp_sub_upper a b).trans (mul_le_mul_of_nonneg_left le (Real.exp_pos a).le)
  have q := exp_sub_upper b a
  rw [abs_sub_comm b] at q
  replace q := q.trans (mul_le_mul_of_nonneg_left le (Real.exp_pos b).le)
  exact abs_le.mpr ⟨by linarith only [q,mul_nonneg (exp_pos a).le l],
    by linarith only [p,mul_nonneg (exp_pos b).le l]⟩

theorem gibbs_mass (ν : Law F) (le : ∀ V, |Z V-W V| ≤ δ) (i : Mark F) (h : i ∈ ν.atoms) :
    |(gibbs ν Z).mass i-(gibbs ν W).mass i| ≤
      ((gibbs ν Z).mass i+(gibbs ν W).mass i)*(2*δ) := by
  have l : |(Z i.2-logSum ν Z)-(W i.2-logSum ν W)| ≤ 2*δ := by
    rw [show (Z i.2-logSum ν Z)-(W i.2-logSum ν W) =
      (Z i.2-W i.2)-(logSum ν Z-logSum ν W) by ring,two_mul]
    exact (abs_sub _ _).trans (add_le_add (le _) (logSum_move ν le))
  simp only [gibbs,← mul_sub,abs_mul,abs_of_nonneg (ν.pos i h),← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_change l) (ν.pos i h)

theorem gibbs_lipschitz (ν : Law F) (le : ∀ V, |Z V-W V| ≤ δ)
    {p : Rot F → E} (small : ∀ V, ‖p V‖ ≤ 1) :
    ‖(gibbs ν Z).mean p-(gibbs ν W).mean p‖ ≤ 4*δ := by
  let μ := gibbs ν Z
  let ξ := gibbs ν W
  change ‖∑ i ∈ ν.atoms, μ.mass i • p i.2 - ∑ i ∈ ν.atoms, ξ.mass i • p i.2‖ ≤ _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have q : ∑ i ∈ ν.atoms, (μ.mass i+ξ.mass i)*(2*δ) = 4*δ := by
    rw [← sum_mul,sum_add_distrib,show ∑ i ∈ ν.atoms, μ.mass i = 1 from μ.total,
      show ∑ i ∈ ν.atoms, ξ.mass i = 1 from ξ.total]
    ring
  refine le_trans ?_ q.le
  apply sum_le_sum
  intro i hi
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (small _)).trans (gibbs_mass ν le _ hi)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Quantitative continuity of both tilted moments as functions of a linear reward and a quadratic penalty. -/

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

def utility (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) (V : Rot F) :=
  L*(⟪V x,g⟫-⟪dyad (V x),M⟫)

def posterior (ν : Law F) (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) :=
  gibbs ν (utility L x g M)

def response (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  bary (posterior ν L x g M) x

def output (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  second (posterior ν L x g M) x

theorem dyad_test (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) : |⟪dyad x,M⟫| ≤ ‖M‖ := by
  exact (norm_inner_le_norm (𝕜 := ℝ) (dyad x) M).trans
    (mul_le_of_le_one_left (norm_nonneg _) (dyad_le p))

theorem utility_change (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (V : Rot F) :
    |utility L x g M V-utility L x h N V| ≤ L*(‖g-h‖+‖M-N‖) := by
  have y : ‖V x‖ ≤ 1 := (V.norm_map _).le.trans p
  have z : utility L x g M V-utility L x h N V =
      L*(⟪g-h,V x⟫-⟪dyad (V x),M-N⟫) := by
    rw [utility,utility,real_inner_comm (V x) (g-h),inner_sub_right,inner_sub_right]
    ring
  rw [z,abs_mul,abs_of_nonneg lp]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (inner_estimate _ y) (dyad_test y _))) lp

theorem response_le (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) (g : F) (p : ‖x‖ ≤ 1) :
    ‖response ν L x M g‖ ≤ 1 := bary_le _ p

theorem output_le (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) (g : F) (p : ‖x‖ ≤ 1) :
    ‖output ν L x M g‖ ≤ 1 := second_le _ p

theorem response_change (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) :
    ‖response ν L x M g-response ν L x N h‖ ≤ 4*(L*(‖g-h‖+‖M-N‖)) :=
  gibbs_lipschitz ν (utility_change lp p) (p := fun V => V x)
    (fun V => (V.norm_map _).le.trans p)

theorem output_change (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) :
    ‖output ν L x M g-output ν L x N h‖ ≤ 4*(L*(‖g-h‖+‖M-N‖)) :=
  gibbs_lipschitz ν (utility_change lp p) (p := fun V => dyad (V x))
    (fun V => dyad_le ((V.norm_map _).le.trans p))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Increasing the quadratic penalty decreases the corresponding moment in the monotonicity pairing. Comparing with the untilted law also controls the total covariance. -/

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

theorem utility_mean (ν : Law F) (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) :
    ν.mean (utility L x g M) = L*(⟪bary ν x,g⟫-⟪second ν x,M⟫) := by
  unfold utility
  rw [ν.factor,mean_sub,bary,second,ν.mean_inner,ν.mean_inner]

theorem output_mono (ν : Law F) (lp : 0 < L) (x g : F) (M N : F ⊗[ℝ] F) :
    ⟪output ν L x M g-output ν L x N g,M-N⟫ ≤ 0 := by
  have z := tilt_mono ν (utility L x g M) (utility L x g N)
  rw [mean_sub,mean_sub,utility_mean,utility_mean,utility_mean,utility_mean,
    ← mul_sub,← mul_sub] at z
  have y := (mul_le_mul_iff_right₀ lp).mp z
  unfold output posterior
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  linarith only [y]

theorem utility_advantage (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (g : F) (M : F ⊗[ℝ] F) :
    ⟪output ν L x M g,M⟫ ≤ ⟪second ν x,M⟫ + 2*‖g‖ := by
  have h := tilt_gain ν (utility L x g M)
  rw [utility_mean,utility_mean] at h
  have e := (mul_le_mul_iff_right₀ lp).mp h
  have v (ξ : Law F) : |⟪bary ξ x,g⟫| ≤ ‖g‖ := by
    rw [real_inner_comm]
    exact inner_estimate _ (bary_le _ p)
  unfold output posterior
  linarith only [e,(abs_le.mp (v ν)).1,(abs_le.mp (v (gibbs ν (utility L x g M)))).2]

theorem output_change_penalty (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (g : F) (M N : F ⊗[ℝ] F) :
    ‖output ν L x M g-output ν L x N g‖ ≤ 4*L*‖M-N‖ := by
  simpa only [sub_self,norm_zero,zero_add,mul_assoc] using
    output_change (g := g) (h := g) (M := M) (N := N) ν lp p

theorem response_change_penalty (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (g : F) (M N : F ⊗[ℝ] F) :
    ‖response ν L x M g-response ν L x N g‖ ≤ 4*L*‖M-N‖ := by
  simpa only [sub_self,norm_zero,zero_add,mul_assoc] using
    response_change (g := g) (h := g) (M := M) (N := N) ν lp p

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Truncate the Gaussian reward to a fixed ball before tilting. This makes the required near-invariance estimates uniform, including at large inputs. -/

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

def reward (L : ℝ) (g : F) := L • radial L g

theorem reward_norm (lp : 0 < L) (g : F) : ‖reward L g‖ ≤ L := by
  rw [reward,norm_smul,Real.norm_of_nonneg lp.le]
  exact mul_le_of_le_one_right lp.le (radial_small lp g)

theorem reward_le (lp : 0 < L) (g : F) : ‖reward L g‖ ≤ ‖g‖ := by
  rw [reward,norm_smul,Real.norm_of_nonneg lp.le,radial_norm lp,← mul_div_assoc,
    div_le_iff₀ (radial_pos lp g),mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)

theorem reward_eq (lp : 0 < L) (h : ‖g‖ ≤ L) : reward L g = g := by
  rw [reward,radial,max_eq_left h,smul_inv_smul₀ lp.ne']

theorem reward_move (lp : 0 < L) (g h : F) : ‖reward L g-reward L h‖ ≤ 2*‖g-h‖ := by
  rw [reward,reward,← smul_sub,norm_smul,Real.norm_of_nonneg lp.le]
  exact radial_move lp g h

theorem reward_rot (L : ℝ) (V : Rot F) (g : F) : reward L (V g) = V (reward L g) := by
  rw [reward,reward,radial_rot,map_smul]

theorem reward_cont (lp : 0 < L) : Continuous (reward (F := F) L) :=
  continuous_const.smul (radial_cont lp)

theorem response_move (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g h : F) :
    ‖response ν L x M g-response ν L x M h‖ ≤ 4*L*‖g-h‖ := by
  simpa only [sub_self,norm_zero,add_zero,mul_assoc] using
    response_change (M := M) (N := M) (g := g) (h := h) ν lp p

theorem response_cont (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (response ν L x M) :=
  (lipschitzWith_iff_norm_sub_le (C := ⟨4*L,by positivity⟩) |>.mpr
    (response_move ν lp p M)).continuous

theorem output_cont (ν : Law F) (lp : 0 ≤ L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (output ν L x M) := by
  apply LipschitzWith.continuous (K := ⟨4*L,by positivity⟩)
  refine (lipschitzWith_iff_norm_sub_le (f := output ν L x M) (C := ⟨4*L,by positivity⟩)).mpr ?_
  intro g h
  change ‖output ν L x M g-output ν L x M h‖ ≤ 4*L*‖g-h‖
  simpa only [sub_self,norm_zero,add_zero,mul_assoc] using
    output_change (M := M) (N := M) (g := g) (h := h) ν lp p

def fieldAt (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) := response ν L x M ∘ reward L

def matrixAt (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) := output ν L x M ∘ reward L

theorem field_fit (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    FitsOrbit ν x (fieldAt ν L x M) :=
  ⟨(response_cont ν lp.le p M).comp (reward_cont lp),
    fun g => ⟨posterior ν L x (reward L g) M,Subset.rfl,rfl⟩⟩

theorem field_move (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g h : F) :
    ‖fieldAt ν L x M g-fieldAt ν L x M h‖ ≤ 8*L*‖g-h‖ := by
  refine (response_move ν lp.le p M _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (reward_move lp g h) lp.le]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The untruncated log partition function has unit Lipschitz constant and the conditional first moment is a subgradient at every point. -/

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

def potential (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  logSum ν (utility L x g M) / L

theorem potential_move (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g h : F) :
    |potential ν L x M g-potential ν L x M h| ≤ ‖g-h‖ := by
  rw [potential,potential,← sub_div,abs_div,abs_of_pos lp,div_le_iff₀ lp,mul_comm]
  simpa only [sub_self,norm_zero,add_zero] using logSum_move ν
    (utility_change (M := M) (N := M) (g := g) (h := h) lp.le p)

theorem potential_cont (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (potential ν L x M) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_norm_sub_le.mpr
  simpa only [NNReal.coe_one,one_mul,Real.norm_eq_abs] using potential_move ν lp p M

theorem potential_plane (ν : Law F) (lp : 0 < L) (x : F) (M : F ⊗[ℝ] F) (g h : F) :
    ⟪response ν L x M g,h-g⟫ ≤ potential ν L x M h-potential ν L x M g := by
  rw [potential,potential,← sub_div,le_div_iff₀ lp,mul_comm,inner_sub_right]
  refine le_trans ?_ (logSum_tangent ν (utility L x g M) (utility L x h M))
  rw [mean_sub,utility_mean,utility_mean]
  unfold response posterior
  exact le_of_eq (by ring)

theorem potential_integrable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Integrable (potential ν L x M) (stdGaussian F) := by
  let c := potential ν L x M 0
  have e : Integrable (fun g : F => ‖g‖ + |c|) (stdGaussian F) :=
    IsGaussian.integrable_id.norm.add (integrable_const _)
  refine e.mono' (potential_cont ν lp p M).aestronglyMeasurable (.of_forall fun g => ?_)
  have l := potential_move ν lp p M g 0
  rw [sub_zero] at l
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans l)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A Lipschitz operator with nonpositive monotonicity pairing has a unique fixed point. A damped iteration is a strict contraction in the Hilbert norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : F → F} {a K L : ℝ}

theorem damped_step (x y : F) (d : ⟪y,x⟫ ≤ 0) (l : ‖y‖ ≤ K*‖x‖)
    (p : 0 < a) (s : a ≤ 1) (w : a*(1+K^2) ≤ 1) :
    ‖(1-a) • x+a • y‖ ≤ (1-a/2)*‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s),
    Real.norm_of_nonneg p.le,real_inner_smul_left,real_inner_smul_right,real_inner_comm y x]
  have g := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s)
    (mul_nonpos_of_nonneg_of_nonpos p.le d)
  have h := pow_le_pow_left₀ (mul_nonneg p.le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left l p.le) 2
  have z := mul_le_mul_of_nonneg_right w (mul_nonneg p.le (sq_nonneg ‖x‖))
  linarith only [g,h,z,sq_nonneg (a*‖x‖)]

theorem damped [CompleteSpace F] (l : ∀ x y, ‖T x-T y‖ ≤ K*‖x-y‖)
    (d : ∀ x y, ⟪T x-T y,x-y⟫ ≤ 0) : ∃ x, T x = x := by
  let a := (1+K^2)⁻¹
  have p : 0 < a := by unfold a; positivity
  have s : a ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg K))
  have w : a*(1+K^2) ≤ 1 := (inv_mul_cancel₀ (by positivity : 1+K^2 ≠ 0)).le
  let R := fun x => (1-a) • x+a • T x
  let C : NNReal := ⟨1-a/2,by linarith⟩
  have h : ContractingWith C R := by
    refine ⟨NNReal.coe_lt_coe.mp (show 1-a/2 < (1:ℝ) by linarith),?_⟩
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have v := damped_step _ _ (d x y) (l x y) p s w
    unfold R
    rw [add_sub_add_comm,← smul_sub,← smul_sub]
    exact v
  let x := h.fixedPoint R
  have e : (1-a) • x+a • T x = x := h.fixedPoint_isFixedPt
  rw [sub_smul,one_smul,sub_add_eq_add_sub,sub_eq_iff_eq_add] at e
  exact ⟨x,(smul_right_injective F p.ne') (add_left_cancel e)⟩

theorem damped_residual (d : ∀ x y, ⟪T x-T y,x-y⟫ ≤ 0) {x y : F} (fix : T x = x) :
    ‖x-y‖ ≤ ‖T y-y‖ := by
  by_cases e : x-y = 0
  · rw [e,norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr e)
  have h := d x y
  rw [fix] at h
  rw [← sq,← real_inner_self_eq_norm_sq]
  refine le_trans ?_ (real_inner_le_norm (T y-y) (x-y))
  rw [inner_sub_left] at h ⊢
  rw [inner_sub_left]
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Finite vector averages and Gaussian integration, in a form that can be combined before choosing the penalty. -/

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
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type} [Fintype I] {v w : I → E} {f g : F → E} {c : ℝ}

def vAvg (v : I → E) := (Fintype.card I:ℝ)⁻¹ • ∑ i, v i

theorem vAvg_inner (v : I → E) (x : E) :
    ⟪vAvg v,x⟫ = univ.expect (fun i => ⟪v i,x⟫) := by
  rw [vAvg,real_inner_smul_left,sum_inner,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem vAvg_sub (v w : I → E) :
    vAvg v - vAvg w = vAvg (fun i => v i-w i) := by
  rw [vAvg,vAvg,vAvg,sum_sub_distrib,smul_sub]

theorem vAvg_le [Nonempty I] (le : ∀ i, ‖v i‖ ≤ c) : ‖vAvg v‖ ≤ c := by
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [vAvg,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_le_iff₀ p]
  exact (norm_sum_le _ _).trans ((sum_le_sum (s := univ) (fun i _ => le i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

theorem vAvg_const [Nonempty I] (x : E) : vAvg (fun _ : I => x) = x := by
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [vAvg,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ p.ne']

theorem vAvg_map (v : I → E) (R : Rot E) :
    R (vAvg v) = vAvg (fun i => R (v i)) := by simp only [vAvg,map_smul,map_sum]

variable [MeasurableSpace F] {ρ : Measure F} [CompleteSpace E]

theorem inner_avg (h : Integrable f ρ) (x : E) :
    ⟪∫ y, f y ∂ρ,x⟫ = ∫ y, ⟪f y,x⟫ ∂ρ := by
  rw [real_inner_comm,← integral_inner h]
  exact integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem unit_integrable [IsProbabilityMeasure ρ] (m : AEStronglyMeasurable f ρ)
    (le : ∀ x, ‖f x‖ ≤ c) : Integrable f ρ :=
  (integrable_const c).mono' m (.of_forall le)

omit [CompleteSpace E] in
theorem integral_uniform [IsProbabilityMeasure ρ] (le : ∀ x, ‖f x‖ ≤ c) :
    ‖∫ y, f y ∂ρ‖ ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (μ := ρ) (.of_forall le)

omit [CompleteSpace E] in
theorem integral_difference [IsProbabilityMeasure ρ] (a : Integrable f ρ)
    (b : Integrable g ρ) (le : ∀ x, ‖f x-g x‖ ≤ c) :
    ‖(∫ y, f y ∂ρ) - ∫ y, g y ∂ρ‖ ≤ c := by
  rw [← integral_sub a b]
  exact integral_uniform le

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The averaged conditional second moment at one input vector, with monotonicity and Lipschitz constants independent of the dimension. -/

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
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

def interim (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) :=
  ∫ g, matrixAt ν L x M g ∂stdGaussian F

theorem matrix_int (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Integrable (matrixAt ν L x M) (stdGaussian F) :=
  unit_integrable ((output_cont ν lp.le p M).comp
    (reward_cont lp)).aestronglyMeasurable (fun g => output_le ν L M (reward L g) p)

omit [BorelSpace F] in
theorem interim_le (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    ‖interim ν L x M‖ ≤ 1 :=
  integral_uniform (fun g => output_le ν L M (reward L g) p)

theorem interim_inner (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M N : F ⊗[ℝ] F) :
    ⟪interim ν L x M,N⟫ = ∫ g, ⟪matrixAt ν L x M g,N⟫ ∂stdGaussian F :=
  inner_avg (matrix_int ν lp p M) _

theorem interim_id (ν : Law F) (lp : 0 < L) (p : ‖x‖ = 1) (M : F ⊗[ℝ] F) :
    ⟪interim ν L x M,vec (1 : F →L[ℝ] F)⟫ = 1 := by
  rw [interim_inner ν lp p.le]
  simp [matrixAt,output,second_id,p]

theorem interim_move (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M N : F ⊗[ℝ] F) :
    ‖interim ν L x M-interim ν L x N‖ ≤ 4*L*‖M-N‖ :=
  integral_difference (matrix_int ν lp p M) (matrix_int ν lp p N)
    (fun g => output_change_penalty ν lp.le p (reward L g) M N)

theorem interim_mono (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M N : F ⊗[ℝ] F) :
    ⟪interim ν L x M-interim ν L x N,M-N⟫ ≤ 0 := by
  rw [inner_sub_left,interim_inner ν lp p,interim_inner ν lp p,sub_nonpos]
  apply integral_mono ((matrix_int ν lp p M).inner_const _) ((matrix_int ν lp p N).inner_const _)
  intro g
  exact sub_nonpos.mp ((inner_sub_left _ _ _).ge.trans
    (output_mono ν lp x (reward L g) M N))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The quadratic penalty solves a single fixed point equation averaged over all inputs. Monotonicity gives a linear perturbation bound at this solution. -/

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
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable [Nonempty I]

def mixture (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) :=
  vAvg (fun i => interim ν L (e i) M)

omit [BorelSpace F] in
theorem mixture_le (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) : ‖mixture e ν L M‖ ≤ 1 :=
  vAvg_le fun i => interim_le ν L (e.orthonormal.norm_eq_one i).le M

theorem mixture_id (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) :
    ⟪mixture e ν L M,vec (1 : F →L[ℝ] F)⟫ = 1 := by
  rw [mixture,vAvg_inner]
  refine (expect_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (Fintype.expect_const _)
  exact fun i _ => interim_id ν lp (e.orthonormal.norm_eq_one i) M

theorem mixture_move (ν : Law F) (lp : 0 < L) (M N : F ⊗[ℝ] F) :
    ‖mixture e ν L M-mixture e ν L N‖ ≤ 4*L*‖M-N‖ := by
  rw [mixture,mixture,vAvg_sub]
  exact vAvg_le fun i => interim_move ν lp (e.orthonormal.norm_eq_one i).le M N

theorem mixture_mono (ν : Law F) (lp : 0 < L) (M N : F ⊗[ℝ] F) :
    ⟪mixture e ν L M-mixture e ν L N,M-N⟫ ≤ 0 := by
  rw [mixture,mixture,vAvg_sub,vAvg_inner]
  exact expect_le univ_nonempty fun i _ =>
    interim_mono ν lp (e.orthonormal.norm_eq_one i).le M N

def correction (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) := L • mixture e ν L M

theorem correction_mono (ν : Law F) (lp : 0 < L) (M N : F ⊗[ℝ] F) :
    ⟪correction e ν L M-correction e ν L N,M-N⟫ ≤ 0 := by
  rw [correction,correction,← smul_sub,real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos lp.le (mixture_mono e ν lp M N)

theorem penalty_exists (ν : Law F) (lp : 0 < L) : ∃ M, correction e ν L M = M := by
  refine damped (K := L*(4*L)) ?_ (correction_mono e ν lp)
  intro M N
  rw [correction,correction,← smul_sub,norm_smul,Real.norm_of_nonneg lp.le,mul_assoc L]
  exact mul_le_mul_of_nonneg_left (mixture_move e ν lp M N) lp.le

omit [BorelSpace F] in
theorem penalty_norm (lp : 0 < L) (fix : correction e ν L M = M) : ‖M‖ ≤ L := by
  conv_lhs => rw [← fix,correction,norm_smul,Real.norm_of_nonneg lp.le]
  exact mul_le_of_le_one_right lp.le (mixture_le _ _ _ _)

theorem penalty_move (lp : 0 < L) (fix : correction e ν L M = M) (N : F ⊗[ℝ] F) :
    ‖M-N‖ ≤ ‖correction e ν L N-N‖ :=
  damped_residual (correction_mono e ν lp) fix

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
