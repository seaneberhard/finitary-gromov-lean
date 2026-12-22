/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalGaussianFour
public import PowerGap.IntervalSphericalCode
public import PowerGap.PilotPrelude

/-! The exact fourth moment of four real linear forms by expanding the polarized sum and difference. -/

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
end BGT.Gap.Power.Rotations.Interval
end

/-! The first absolute Gaussian moment bounds the squared length of every vector of norm at most two. These rough constants suffice for the exponential tilt. -/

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
end BGT.Gap.Power.Rotations.Interval
end

/-! Control of the mean absolute deviation under a finite exponential tilt from a one-sided increase of the log partition function. -/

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
end BGT.Gap.Power.Rotations.Interval
end

/-! Gaussian integration of the absolute deviation. The inner integral is a finite weighted average, with no differentiation or regularization. -/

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
end BGT.Gap.Power.Rotations.Interval
end

/-! The average change of a Lipschitz function under independent Gaussian noise is quadratic in the amplitude. No derivative estimates enter. -/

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

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

variable {p : F → ℝ}

theorem scale_int (move : ∀ g h, |p g-p h| ≤ ‖g-h‖) (c : Continuous p) (r : ℝ) :
    Integrable (fun g => p (r • g)) (stdGaussian F) := by
  refine ((gaussNorm.const_mul |r|).add (integrable_const |p 0|)).mono'
    (by fun_prop) (.of_forall fun g => ?_)
  have h := move (r • g) 0
  rw [sub_zero,norm_smul,Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

theorem add_int (move : ∀ g h, |p g-p h| ≤ ‖g-h‖) (c : Continuous p) (s : ℝ) :
    Integrable (fun g => p (g.1+s • g.2)) (twins F) := by
  have e : (1:ℝ)^2+s^2 = (√(1+s^2))^2 := by rw [one_pow,Real.sq_sqrt (by positivity)]
  simpa only [mixGauss,one_smul] using scaled_int e (by positivity) c (scale_int move c _)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem scale_increase (move : ∀ g h, |p g-p h| ≤ ‖g-h‖) (s : ℝ) (g : F) :
    p (√(1+s^2) • g)-p g ≤ s^2*‖g‖ := by
  have a := move (√(1+s^2) • g) g
  refine ((le_abs_self _).trans a).trans ?_
  rw [show √(1+s^2) • g-g = (√(1+s^2)-1) • g by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
      (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [sub_le_iff_le_add]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (s^2)]⟩

theorem noise_increase [Nontrivial F] (move : ∀ g h, |p g-p h| ≤ ‖g-h‖)
    (c : Continuous p) (u : Integrable p (stdGaussian F)) (s : ℝ) :
    (∫ g, ∫ h, p (g+s • h) ∂stdGaussian F ∂stdGaussian F) - ∫ g, p g ∂stdGaussian F ≤
      s^2*dR F := by
  have h := add_int move c s
  rw [← integral_prod _ h,add_law s c,← integral_sub (scale_int move c _) u]
  refine (integral_mono (int_sub (scale_int move c _) u) (gaussNorm.const_mul (s^2))
    (scale_increase move s)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left gaussNorm_le (sq_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The expected length deficit of the tilted mean, including the cost of clipping a large Gaussian reward. Only first and fourth Gaussian moments are used. -/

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

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem raw_deficit [Nontrivial F] (ν : Law F) (lp : 0 < L) (hx : ‖x‖ = 1)
    (M : F ⊗[ℝ] F) (sp : 0 ≤ s) :
    L*s*(1-meanSq (response ν L x M)) ≤ 32*(L*(s^2*dR F)+1) := by
  have c := potential_cont ν lp hx.le M
  have b := potential_move ν lp hx.le M
  have v := potential_integrable ν lp hx.le M
  have n := noise_increase b c v s
  have a := (add_int b c s).integral_prod_left
  have u := integrable_const (μ := stdGaussian F) (1:ℝ)
  have i := meanSq_int (response_cont ν lp.le hx.le M) fun g => response_le ν L M g hx.le
  have l := integral_mono ((int_sub u i).const_mul (L*s))
    ((int_add ((int_sub a v).const_mul L) u).const_mul 32) (first_deficit ν lp hx M sp)
  rw [integral_const_mul,integral_const_mul,integral_add ((int_sub a v).const_mul L) u,
    integral_sub u i,integral_const_mul,integral_sub a v,integral_const,probReal_univ,
    one_smul] at l
  exact l.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left n lp.le) le_rfl) (by norm_num))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem clip_deficit (ν : Law F) (lp : 0 < L) (hx : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g : F) :
    ‖response ν L x M g‖^2 ≤ ‖fieldAt ν L x M g‖^2+‖g‖/L := by
  rcases le_total ‖g‖ L with h|h
  · simp only [fieldAt,Function.comp_apply,reward_eq lp h]
    exact le_add_of_nonneg_right (by positivity)
  · exact (pow_le_one₀ (norm_nonneg _) (response_le ν L M g hx)).trans
      (le_add_of_nonneg_of_le (sq_nonneg _) ((one_le_div lp).mpr h))

theorem clip_mean [Nontrivial F] (ν : Law F) (lp : 0 < L) (hx : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    meanSq (response ν L x M) ≤ meanSq (fieldAt ν L x M)+dR F/L := by
  have a := meanSq_int (response_cont ν lp.le hx M) fun g => response_le ν L M g hx
  have b := meanSq_int (field_fit ν lp hx M).1
    (fun g => response_le ν L M (reward L g) hx)
  have n := (gaussNorm (F := F)).div_const L
  refine (integral_mono a (int_add b n) (clip_deficit ν lp hx M)).trans ?_
  rw [integral_add b n,integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right gaussNorm_le lp.le)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Use the same energy ratio to set the covariance threshold and the target mean-square error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t : ℕ} {a b d z w y : ℝ}

def energyRatio (t : ℕ) (a : ℝ) := a/invPower t 3

theorem ratio_one (big : 6000001 ≤ t) (h : invPower t 3 < a) :
    1 ≤ energyRatio t a := (one_le_div (invPower_pos big _)).mpr h.le

theorem ratio_energy (big : 6000001 ≤ t) (a : ℝ) :
    energyRatio t a*invPower t 3 = a := div_mul_cancel₀ _ (invPower_pos big _).ne'

theorem ratio_margin (big : 6000001 ≤ t) (p : 0 < d) (dim : d ≤ power t 300000)
    (h : invPower t 3 < a) :
    energyRatio t a*invPower t 300004 ≤ a/d-2*(tower t 4)⁻¹ := by
  have u := ratio_one big h
  have v : (tower t 4)⁻¹ ≤ energyRatio t a*invPower t 300004 :=
    ((inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
      (polynomial_le_tower big (by decide) _ (by decide))).trans
        (le_mul_of_one_le_left (invPower_pos big _).le u)
  have l : energyRatio t a*invPower t 300003 ≤ a/d := by
    rw [← invPower_mul t 3 300000,← mul_assoc,ratio_energy big,invPower,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left ((invPower_pos big _).trans h).le p dim
  have m := mul_le_mul_of_nonneg_left (invPower_gain big (by decide : 300003 < 300004)
    (by norm_num : (3:ℝ) ≤ 6000001)) (zero_le_one.trans u)
  linarith only [l,v,m]

theorem scaled_variance (big : 6000001 ≤ t) (h : invPower t 3 < a)
    (v : z ≤ invPower t 8500*a) :
    3*(invPower t 293589)^2+(invPower t 293589/2)*z ≤
      energyRatio t a^2*invPower t 302091 := by
  have p := invPower_pos big 293589
  have u := ratio_one big h
  have e : z ≤ energyRatio t a^2*invPower t 8503 := by
    refine v.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_self_pow₀ u (by decide : (2:ℕ) ≠ 0)) (invPower_pos big 8503).le))
    rw [← invPower_mul t 3 8500,← mul_assoc,ratio_energy big,mul_comm]
  have f := mul_le_mul_of_nonneg_left e p.le
  rw [mul_left_comm,invPower_mul] at f
  have m := (invPower_mono big (by decide : 293589+8503 ≤ 293589*2)).trans
    (le_mul_of_one_le_left (invPower_pos big _).le (one_le_pow₀ u (n := 2)))
  have w := mul_le_mul_of_nonneg_left (invPower_gain big (by decide : 302091 < 293589+8503)
    (by norm_num : (4:ℝ) ≤ 6000001)) (sq_nonneg (energyRatio t a))
  rw [sq (invPower t 293589),invPower_mul]
  linarith only [m,f,w,mul_nonneg (sq_nonneg (energyRatio t a)) (invPower_pos big (293589+8503)).le]

theorem ratio_rank (big : 6000001 ≤ t) (y : ℝ) :
    y^2*invPower t 306425 ≤ power t 293588*(y*invPower t 300005)^2 := by
  rw [mul_pow,mul_left_comm (power t _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sq (invPower t 300005),invPower_mul,invPower,invPower,← one_div,← div_eq_mul_inv,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,power_mul]
  exact power_mono big (by decide)

theorem ratio_perturbation (big : 6000001 ≤ t) (hy : 1 ≤ y) (p : 0 ≤ w)
    (l : y*invPower t 300004*w ≤ b+y*invPower t 300005*w) :
    invPower t 300005*w ≤ b := by
  have u := mul_le_mul_of_nonneg_left (invPower_gain big (by decide : 300004 < 300005)
    (by norm_num : (2:ℝ) ≤ 6000001)) (zero_le_one.trans hy)
  have v := le_mul_of_one_le_left (invPower_pos big 300005).le hy
  linarith only [l,mul_le_mul_of_nonneg_right u p,mul_le_mul_of_nonneg_right v p]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The length part of the orbit loss is negligible. Every remaining witness has substantial energy in its retained transverse component. -/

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

theorem deficit_budget (big : 6000001 ≤ t) {d w y : ℝ} (dim : d ≤ power t 300000)
    (b : temp t*invPower t 450000*w ≤ 32*(temp t*((invPower t 450000)^2*d)+1))
    (h : y ≤ w+d/temp t) : y ≤ invPower t 12888 := by
  have p := power_pos big 450000
  have m : temp t*invPower t 450000 = power t 450000 := by
    rw [invPower,← div_eq_mul_inv,div_eq_iff p.ne',power_mul]
    rfl
  have z : temp t*((invPower t 450000)^2*d) = d := by
    rw [sq,← mul_assoc,← mul_assoc,m,invPower,mul_inv_cancel₀ p.ne',one_mul]
  rw [m,z] at b
  have l : 64*power t 300000 ≤ power t 450000*invPower t 12889 := by
    rw [invPower,← div_eq_mul_inv,le_div_iff₀ (power_pos big _),mul_assoc,power_mul]
    exact power_gain big (by decide) (by norm_num)
  have v : w ≤ invPower t 12889 := le_of_mul_le_mul_left
    (b.trans ((show 32*(d+1) ≤ 64*power t 300000 by
      linarith only [dim,power_one big 300000]).trans l)) p
  have a : d/temp t ≤ invPower t 12889 := by
    rw [invPower,← one_div,div_le_div_iff₀ (temp_pos big) (power_pos big _),one_mul]
    refine (mul_le_mul_of_nonneg_right dim (power_pos big _).le).trans ?_
    rw [power_mul,temp]
    exact power_mono big (by decide)
  exact h.trans ((add_le_add v a).trans ((two_mul _).symm.le.trans
    (invPower_gain big (by decide) (by norm_num))))

omit [DecidableEq (Rot F)] in
theorem field_deficit (big : 6000001 ≤ t) (dim : finrank ℝ F ≤ t^300000)
    (ν : Law F) (p : ‖x‖ = 1) (M : F ⊗[ℝ] F) :
    1-meanSq (fieldAt ν (temp t) x M) ≤ invPower t 12888 := by
  have l : dR F ≤ power t 300000 := Nat.cast_le.mpr dim
  exact deficit_budget big l (raw_deficit ν (temp_pos big) p M
    (invPower_pos big _).le) (by linarith only [clip_mean ν (temp_pos big) p.le M])

theorem Selected.energy (s : Selected big k u B ν x M T) :
    invPower t 3 < meanSq (kept ν t x M T) :=
  s.large (field_deficit big s.family.dim ν s.unit M)

theorem covariance_margin (big : 6000001 ≤ t) {d : ℝ} (p : 0 < d) (dim : d ≤ power t 300000)
    (h : invPower t 3 < a) :
    invPower t 300004 ≤ a/d-2*(tower t 4)⁻¹ := by
  have l : invPower t 300003 ≤ a/d := by
    rw [show invPower t 300003 = invPower t 3 / power t 300000 by
      rw [div_eq_mul_inv]; exact (invPower_mul t 3 300000).symm]
    exact (div_le_div_of_nonneg_left (invPower_pos big 3).le p dim).trans
      (div_le_div_of_nonneg_right h.le p.le)
  have v : (tower t 4)⁻¹ ≤ invPower t 300004 :=
    (inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr (polynomial_le_tower big (by decide) _ (by decide))
  linarith only [v,l,invPower_gain big (by decide : 300003 < 300004)
    (by norm_num : (3:ℝ) ≤ 6000001)]

theorem Selected.lower (s : Selected big k u B ν x M T) (z : F) (hz : z ∈ Tᗮ) :
    energyRatio t (meanSq (kept ν t x M T))*invPower t 300004 * ‖z‖^2 ≤ ⟪moment (kept ν t x M T),dyad z⟫ := by
  have e := (s.axis z).2
  rw [starProjection_eq_self_iff.mpr hz] at e
  exact (mul_le_mul_of_nonneg_right (ratio_margin big dR_pos
    (Nat.cast_le.mpr s.family.dim) s.energy) (sq_nonneg _)).trans e

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Rotate two independent standard vectors through an angle. Position and velocity remain independent standard vectors at every time. -/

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

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

def spinPair (u : ℝ) (z : F × F) :=
  linearPair (cos u) (sin u) (-sin u) (cos u) z

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_cont (u : ℝ) : Continuous (spinPair (F := F) u) := linearPair_cont

theorem spin_law (u : ℝ) : MeasurePreserving (spinPair u) (twins F) (twins F) := by
  refine ⟨(spin_cont _).measurable,gaussian_rot F ?_ ?_ (by ring)⟩
  · linarith only [Real.sin_sq_add_cos_sq u]
  · rw [neg_sq,Real.sin_sq_add_cos_sq]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_zero (z : F × F) : (spinPair 0 z).1 = z.1 := by simp [spinPair,linearPair]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_end (z : F × F) : (spinPair (Real.pi/2) z).1 = z.2 := by simp [spinPair,linearPair]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spin_add (u v : ℝ) (z : F × F) :
    (spinPair (u+v) z).1 = cos v • (spinPair u z).1 + sin v • (spinPair u z).2 := by
  simp only [spinPair,linearPair,Real.cos_add,Real.sin_add]
  module

theorem spin_cos (u : ℝ) : 0 ≤ 1-cos u ∧ 1-cos u ≤ u^2 := by
  have h := Real.cos_two_mul' (u/2)
  rw [show 2*(u/2) = u by ring] at h
  have s := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs : |sin (u/2)| ≤ |u/2|) 2
  rw [sq_abs,sq_abs] at s
  constructor
  · exact sub_nonneg.mpr (Real.cos_le_one _)
  · linarith only [h,s,Real.sin_sq_add_cos_sq (u/2),sq_nonneg u]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An upper bound on one squared increment of a convex function using its supporting vectors at the two endpoints. -/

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

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

def spinScore (f : F → F) (v : ℝ) (z : F × F) : ℝ :=
  2*v^4*‖z.1‖^2 + 2*v^2*⟪f z.1,z.2⟫^2

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_pos (f : F → F) (v : ℝ) (z : F × F) : 0 ≤ spinScore f v z := by
  unfold spinScore
  positivity

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_neg (f : F → F) (v : ℝ) (z : F × F) :
    spinScore f (-v) z = spinScore f v z := by unfold spinScore; ring

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_plane (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (z : F × F) :
    ⟪f z.1,cos v • z.1 + sin v • z.2 - z.1⟫^2 ≤ spinScore f v z := by
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have y : |⟪f z.1,z.1⟫| ≤ ‖z.1‖ := by rw [real_inner_comm]; exact inner_estimate _ (b _)
  have l : ((1-cos v)*⟪f z.1,z.1⟫)^2 ≤ v^4*‖z.1‖^2 := by
    rw [← sq_abs,abs_mul,abs_of_nonneg (spin_cos v).1]
    refine (pow_le_pow_left₀ (mul_nonneg (spin_cos v).1 (abs_nonneg _))
      (mul_le_mul (spin_cos v).2 y (abs_nonneg _) (sq_nonneg _)) _).trans_eq ?_
    ring
  have s := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs : |sin v| ≤ |v|) 2
  rw [sq_abs,sq_abs] at s
  unfold spinScore
  linarith only [l,mul_le_mul_of_nonneg_right s (sq_nonneg ⟪f z.1,z.2⟫),
    sq_nonneg ((1-cos v)*⟪f z.1,z.1⟫+sin v*⟪f z.1,z.2⟫)]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_upper (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (u v : ℝ) (z : F × F)
    (e : p (spinPair (u+v) z).1 ≤ p (spinPair u z).1) :
    (p (spinPair u z).1-p (spinPair (u+v) z).1)^2 ≤ spinScore f v (spinPair u z) := by
  have l := h (spinPair u z).1 (spinPair (u+v) z).1
  refine (pow_le_pow_left₀ (sub_nonneg.mpr e)
    (show _ ≤ -⟪f (spinPair u z).1,(spinPair (u+v) z).1-(spinPair u z).1⟫
      by linarith only [l]) 2).trans ?_
  rw [neg_sq,spin_add]
  exact spinScore_plane b v _

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem spinScore_both (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (u v : ℝ) (z : F × F) :
    (p (spinPair u z).1-p (spinPair (u+v) z).1)^2 ≤
      spinScore f v (spinPair u z) + spinScore f v (spinPair (u+v) z) := by
  rcases le_total (p (spinPair (u+v) z).1) (p (spinPair u z).1) with e|e
  · exact (spinScore_upper b h _ _ _ e).trans (le_add_of_nonneg_right (spinScore_pos _ _ _))
  · have l := spinScore_upper b h (u+v) (-v) z (by rwa [add_neg_cancel_right])
    rw [spinScore_neg,add_neg_cancel_right,sub_sq_comm] at l
    exact l.trans (le_add_of_nonneg_left (spinScore_pos _ _ _))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! For an independent pair the integral of the squared velocity component is at most one. This controls the cost of every step of a quarter turn. -/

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

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

def speedSq (f : F → F) (z : F × F) := ⟪f z.1,z.2⟫^2

theorem speed_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (speedSq f) (twins F) := by
  refine (pull_int twins_snd (gaussPow (F := F) 2)).mono'
    (by unfold speedSq; fun_prop) (.of_forall fun p => ?_)
  rw [speedSq,Real.norm_of_nonneg (sq_nonneg _),← sq_abs,real_inner_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) (inner_estimate _ (b _)) _

theorem speed_avg (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ p, speedSq f p ∂twins F) = meanSq f := by
  rw [integral_prod _ (speed_int c b)]
  exact integral_congr_ae (.of_forall fun g => gauss_sq (f g))

theorem score_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) :
    Integrable (spinScore f v) (twins F) :=
  ((pull_int twins_fst (gaussPow (F := F) 2)).const_mul _).add ((speed_int c b).const_mul _)

theorem score_avg (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) :
    (∫ p, spinScore f v p ∂twins F) ≤ 2*v^4*dR F+2*v^2 := by
  change (∫ p, 2*v^4*‖p.1‖^2+2*v^2*speedSq f p ∂twins F) ≤ _
  rw [integral_add ((pull_int twins_fst (gaussPow (F := F) 2)).const_mul _)
    ((speed_int c b).const_mul _),integral_const_mul,integral_const_mul,speed_avg c b,
    pull_avg twins_fst (gaussPow (F := F) 2),gaussNormSq]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (meanSq_le b))

def stepScore (f : F → F) (v : ℝ) (j : ℕ) (p : F × F) :=
  spinScore f v (spinPair (j*v) p) + spinScore f v (spinPair (j*v+v) p)

theorem step_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (j : ℕ) :
    Integrable (stepScore f v j) (twins F) :=
  int_add (pull_int (spin_law _) (score_int c b v)) (pull_int (spin_law _) (score_int c b v))

theorem step_avg (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (j : ℕ) :
    (∫ p, stepScore f v j p ∂twins F) ≤ 4*v^4*dR F+4*v^2 := by
  have a := score_int c b v
  unfold stepScore
  rw [integral_add (pull_int (spin_law _) a) (pull_int (spin_law _) a),
    pull_avg (spin_law _) a,pull_avg (spin_law _) a]
  linarith only [score_avg c b v]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
