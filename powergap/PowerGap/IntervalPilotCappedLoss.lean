/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PowerGap.IntervalPilotWeakObstruction
public import PowerGap.PilotPrelude
public import PowerGap.Reweighted

/-! The weak schedule leaves room for sharply tilted tests and for lifting their supporting words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 2800000
variable {t k m j q : ℕ} {big : 6000001 ≤ t}

def slack (big : 6000001 ≤ t) (k h : ℕ) := (weak big).δ k * tower t h

theorem weak_delta (big : 6000001 ≤ t) (k : ℕ) : 0 < (weak big).δ k := by
  change 0 < gap _ (tower t 180) k
  have p := tower_pos t 180
  unfold gap
  positivity

theorem slack_pos (big : 6000001 ≤ t) (k h : ℕ) : 0 < slack big k h :=
  mul_pos (weak_delta _ _) (tower_pos _ _)

theorem slack_mono (big : 6000001 ≤ t) (k : ℕ) {i j : ℕ} (lt : i ≤ j) :
    slack big k i ≤ slack big k j :=
  mul_le_mul_of_nonneg_left (tower_mono big lt) (weak_delta big k).le

theorem slack_grows (big : 6000001 ≤ t) (k : ℕ) {i j : ℕ} (lt : i < j)
    {c : ℝ} (p : c ≤ tower t i) : c * slack big k i ≤ slack big k j := by
  rw [slack,slack,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weak_delta _ _).le
  exact (mul_le_mul_of_nonneg_right p (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big lt (by omega)))

theorem slack_bound (big : 6000001 ≤ t) (k : ℕ) {i : ℕ} (lt : i < 180) :
    slack big k i ≤ (weak big).τ k := by
  let z := tower t 180
  have zp : 0 < z := tower_pos _ _
  have a : 3*tower t i ≤ z := by
    have b : 3 ≤ tower t 179 := le_trans (by norm_num) (tower_big big _ (by decide))
    exact (mul_le_mul b (tower_mono big (show i ≤ 179 by omega))
      (tower_pos _ _).le (tower_pos _ _).le).trans
        ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  change gap _ z k*tower t i ≤ cut _ z k
  rw [gap_exact zp,mul_right_comm]
  apply mul_le_of_le_one_left (by unfold cut; positivity)
  rw [div_mul_eq_mul_div,div_le_one zp]
  exact a

theorem weak_box (big : 6000001 ≤ t) (k : ℕ) :
    2+(weak big).δ k ≤ tower t 19515*(weak big).δ k := by
  have p := weak_delta big k
  have v : t^19332+2 ≤ t^19333 := by
    have w : 1 ≤ t^19332 := one_le_pow₀ (by omega)
    rw [pow_succ']
    nlinarith
  have e := tensor_power (a := 180) (c := 19515) big v (by decide)
  have z : 3 ≤ tower t 19515*(weak big).δ k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e p.le)
    change 3 ≤ (tower t 180)^(t^19332+2) * gap _ (tower t 180) k
    unfold gap
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (tower_pos _ _).ne')]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (tower_one _ _))
  have w := mul_le_mul_of_nonneg_right (tower_big big 19515 (by decide)) p.le
  linarith only [z,w]

theorem weak_tiny (big : 6000001 ≤ t) (k : ℕ) (v : k*t^280668 < t^300000)
    {i : ℕ} (lt : i < 180) : slack big k i ≤ 1 :=
  (slack_bound big k lt).trans ((weak big).range _ v).2.le

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An explicit weak word budget absorbs both ambient entropy and the additive error required by the tilt. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 2800000
variable {t k m j q : ℕ} {big : 6000001 ≤ t}

def weakFee (t m : ℕ) := t^19515*m^2+t^2400000+1

theorem weak_fee (big : 6000001 ≤ t) (dim : m ≤ t^300000) :
    2*(weakFee t m:ℝ)*tower t 90 ≤ tower t 100 := by
  have tp : 1 ≤ t := by omega
  have one : 1 ≤ t^2400000 := one_le_pow₀ tp
  have e : t^19515*m^2 ≤ t^2400000 := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 2)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  let A := tower t 90
  have p : 1 ≤ A := tower_one _ _
  have h : 6 ≤ A := le_trans (by norm_num) (tower_big big _ (by decide))
  have f : (weakFee t m:ℝ) ≤ 3*A^3 := by
    refine (Nat.cast_le.mpr (show weakFee t m ≤ 3*(t^800000)^3 by
      rw [← pow_mul]
      change weakFee t m ≤ 3*t^2400000
      unfold weakFee
      omega)).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow (t^800000)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (polynomial_le_tower big (by decide) _ (by decide)) 3) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 2))
    (tower_pos _ _).le).trans ?_
  calc
    _ = 6*A^4 := by change 2*(3*A^3)*A = _; ring
    _ ≤ A*A^4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := (pow_succ' _ _).symm.le.trans (tower_raise big (by decide) (by omega))

theorem weak_error (big : 6000001 ≤ t) (k : ℕ) (dim : m ≤ t^300000)
    (step : (j:ℝ)*slack big k 100 ≤ 2) :
    (↑(j*weakFee t m:ℕ):ℝ)*(weak big).δ k ≤ (tower t 90)⁻¹ := by
  rw [← one_div,le_div_iff₀ (tower_pos _ _)]
  apply le_of_mul_le_mul_right _ (tower_pos t 100)
  calc
    _ = (j*slack big k 100)*((weakFee t m:ℝ)*tower t 90) := by
      rw [Nat.cast_mul,slack]; ring
    _ ≤ 2*((weakFee t m:ℝ)*tower t 90) :=
      mul_le_mul_of_nonneg_right step (mul_nonneg (by positivity) (tower_pos _ _).le)
    _ ≤ _ := by rw [← mul_assoc,one_mul]; exact weak_fee big dim

theorem weak_allowed (big : 6000001 ≤ t) (k : ℕ)
    (e : (q:ℝ)*(weak big).δ k ≤ (tower t 90)⁻¹) : Allowed big k q := by
  have p := weak_delta big k
  have bound : (q:ℝ) ≤ tower t 19515 := by
    apply le_of_mul_le_mul_right _ p
    exact e.trans ((inv_le_one_of_one_le₀ (tower_one _ _)).trans
      ((by linarith : 1 ≤ 2+(weak big).δ k).trans (weak_box big k)))
  have v : 4*power t 300000 ≤ tower t 90 :=
    (power_gain big (by decide : 300000 < 300001) (by norm_num)).trans
      (polynomial_le_tower big (by decide) _ (by decide))
  refine ⟨?_,?_,?_⟩
  · have w := bound.trans (tower_mono big (by decide : 19515 ≤ 19700))
    unfold tower at w
    unfold testLength
    exact_mod_cast w
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [testError,invPower,← div_eq_mul_inv,← one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      div_mul_eq_mul_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
    linarith only [v]
  · rw [testError,invPower,← div_eq_mul_inv,← one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      div_mul_eq_mul_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul,mul_assoc]
    have u : 2*power t 300000 ≤ tower t 19515 :=
      (power_gain big (by decide : 300000 < 300001) (by norm_num)).trans
        (polynomial_le_tower big (by decide) _ (by decide))
    exact (mul_le_mul bound u (mul_nonneg (by norm_num) (power_pos big _).le)
      (tower_pos _ _).le).trans ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One finite distribution covers every admissible exponential tilt. The comparison includes the precision and the additive slack separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 2800000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

variable [DecidableEq (Rot F)] [DecidableEq (Rot E)] {v : Fin m → F}

variable [Finite I]

variable {law : Law F}

def dust (big : 6000001 ≤ t) (k : ℕ) := slack big k 100 * (tower t 2400000)⁻¹

structure WeakLaw (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (law : Law F) : Prop where
  index : k*t^280668 < t^300000
  one : 1 ∈ P
  symmetric : ∀ X ∈ P, X⁻¹ ∈ P
  short : ∃ q, Allowed big k q ∧ law.Short P q
  compares : law.Compares P ((weak big).δ k) (slack big k 100) (dust big k)

omit [DecidableEq (Rot F)] in
theorem WeakFamily.index (a : WeakFamily big k u B) : k*t^280668 < t^300000 :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_left
    ((pow_pos (by omega : 0 < t) _).trans_le a.rank)) a.room

omit [DecidableEq (Rot F)] in
theorem WeakFamily.ne (a : WeakFamily big k u B) : u.Nonempty :=
  card_pos.mp ((by positivity : 0 < (2:ℕ)^(finrank ℝ F*t^293598)).trans_le
    (a.size.trans (cost_le_card _ _ _)))

theorem WeakFamily.make_law (a : WeakFamily big k u B) :
    ∃ μ : Law F, WeakLaw big k (relatives u B) μ := by
  have p := slack_pos big k 100
  obtain ⟨j,low,high⟩ := integral_step p (weak_tiny _ _ a.index (by decide))
  obtain ⟨μ,short,test⟩ := short_law (a := t^2400000) (l := t^19515)
    (relatives u B) p (weak_delta big k) (weak_box big k) low le_rfl
  have z := weak_allowed big k (weak_error big k ((Nat.le_add_right _ _).trans a.room) high)
  obtain ⟨i,h⟩ := a.ne
  refine ⟨μ,a.index,?_,?_,⟨_,z,short⟩,test⟩
  · exact mem_image.mpr ⟨(i,i),mem_product.mpr ⟨h,h⟩,inv_mul_cancel _⟩
  · intro X e
    obtain ⟨v,hv,w,hw,rfl⟩ := unpack e
    exact mem_image.mpr ⟨(w,v),mem_product.mpr ⟨hw,hv⟩,by simp⟩

omit [FiniteDimensional ℝ F] in
theorem WeakLaw.words (a : WeakLaw big k P law) :
    ∃ q, Allowed big k q ∧ ∀ i ∈ law.atoms, i.2 ∈ P^q := by
  obtain ⟨q,r,z⟩ := a.short
  refine ⟨q,r,?_⟩
  intro i h
  obtain ⟨l,e⟩ := mem_marks.mp (z h)
  exact pow_subset_pow_right a.one l e

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A symmetric exponential test controls caps at both possible signs of a Gaussian direction. -/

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
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {r a ε : ℝ} {g z x y : F}

theorem gauss_exp (z : F) (a : ℝ) :
    Integrable (fun g => exp (a*⟪z,g⟫)) (stdGaussian F) ∧
    (∫ g, exp (a*⟪z,g⟫) ∂stdGaussian F) = exp (‖z‖^2*a^2/2) := by
  let L := innerSL ℝ z
  have e := IsGaussian.map_eq_gaussianReal (μ := stdGaussian F) L
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian,show ‖L‖ = ‖z‖ from
    innerSL_apply_norm ℝ z] at e
  have c : Continuous (fun b : ℝ => exp (a*b)) := by fun_prop
  constructor
  · refine (integrable_map_measure c.aestronglyMeasurable L.continuous.aemeasurable).mp ?_
    rw [e]
    exact integrable_exp_mul_gaussianReal a
  · have w := integral_map (μ := stdGaussian F) L.continuous.aemeasurable
      c.aestronglyMeasurable
    refine w.symm.trans ?_
    rw [e]
    change mgf (fun b => b) _ a = _
    simp only [mgf_fun_id_gaussianReal,zero_mul,zero_add,Real.coe_toNNReal _ (sq_nonneg _)]

def peak (a : ℝ) (z g : F) :=
  (exp (a*⟪z,g⟫) + exp (-a*⟪z,g⟫)) / exp (a^2/2)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peak_pos (a : ℝ) (z g : F) : 0 < peak a z g := by unfold peak; positivity

theorem peak_integrable (a : ℝ) (z : F) :
    Integrable (peak a z) (stdGaussian F) :=
  ((gauss_exp z a).1.add (gauss_exp z (-a)).1).div_const _

theorem peak_mean (a : ℝ) (p : ‖z‖ ≤ 1) :
    (∫ g, peak a z g ∂stdGaussian F) ≤ 2 := by
  unfold peak
  rw [integral_div,integral_add (gauss_exp z a).1 (gauss_exp z (-a)).1,
    (gauss_exp z a).2,(gauss_exp z (-a)).2,neg_sq,div_le_iff₀ (exp_pos _),two_mul]
  have y : ‖z‖^2*a^2/2 ≤ a^2/2 := by
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) p)
  exact add_le_add (exp_le_exp.mpr y) (exp_le_exp.mpr y)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peak_high (p : 0 ≤ a) (h : a ≤ |⟪z,g⟫|) : exp (a^2/2) ≤ peak a z g := by
  have y := mul_le_mul_of_nonneg_left h p
  rw [peak,le_div_iff₀ (exp_pos _),← Real.exp_add,show a^2/2+a^2/2=a*a by ring]
  rcases le_total 0 ⟪z,g⟫ with r|r
  · rw [abs_of_nonneg r] at y
    exact (exp_le_exp.mpr y).trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [abs_of_nonpos r,mul_neg,← neg_mul] at y
    exact (exp_le_exp.mpr y).trans (le_add_of_nonneg_left (exp_pos _).le)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A simultaneous count for any list of cap axes, with a dimension-free Gaussian expectation per test. -/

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
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {r a ε : ℝ} {g z x y : F}

variable {t k q : ℕ} {big : 6000001 ≤ t} {A : Type} {c : Finset A} {v : A → F}

def capHeight (t : ℕ) := power t 140370

theorem height_pos (big : 6000001 ≤ t) : 0 < capHeight t := power_pos big _

theorem height_grows (big : 6000001 ≤ t) :
    8*(testFactor t:ℝ)^2 ≤ exp ((capHeight t)^2/2) := by
  have y : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have h : (8:ℝ)*(testFactor t:ℝ)^2 ≤ 2^(3+2*t^280730) := by
    rw [testFactor,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm 2,pow_mul]
    norm_num
  refine h.trans ((pow_le_pow_left₀ (by norm_num) y _).trans ?_)
  rw [← Real.exp_nat_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    capHeight,sq,power_mul]
  apply Real.exp_le_exp.mpr
  have g : 10*power t 280730 ≤ power t (140370+140370) :=
    power_gain big (by decide) (by norm_num)
  have m := power_one big 280730
  change 3+2*power t 280730 ≤ power t (140370+140370)/2
  linarith only [g,m]

def peakList (a : ℝ) (c : Finset A) (v : A → F) (g : F) :=
  ∑ i ∈ c, peak a (v i) g

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peakList_nonneg (a : ℝ) (c : Finset A) (v : A → F) (g : F) :
    0 ≤ peakList a c v g := sum_nonneg (fun _ _ => (peak_pos _ _ _).le)

theorem peakList_integrable (a : ℝ) (c : Finset A) (v : A → F) :
    Integrable (peakList a c v) (stdGaussian F) :=
  integrable_finsetSum _ fun _ _ => peak_integrable _ _

theorem peakList_mean (a : ℝ) (le : ∀ i ∈ c, ‖v i‖ ≤ 1) :
    (∫ g, peakList a c v g ∂stdGaussian F) ≤ 2*c.card := by
  unfold peakList
  rw [integral_finsetSum c (fun _ _ => peak_integrable _ _)]
  refine (sum_le_sum (fun i h => peak_mean a (le i h))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peakList_count (big : 6000001 ≤ t) (low : peakList (capHeight t) c v g ≤ 8*c.card) :
    ∃ d : Finset A, testFactor t^2*d.card ≤ c.card ∧
      ∀ i ∈ c, capHeight t ≤ |⟪v i,g⟫| → i ∈ d := by
  classical
  let d := c.filter (fun i => capHeight t ≤ |⟪v i,g⟫|)
  refine ⟨d,?_,fun _ e h => mem_filter.mpr ⟨e,h⟩⟩
  have w : ∑ _i ∈ d, 8*(testFactor t:ℝ)^2 ≤ 8*(c.card:ℝ) := by
    refine le_trans ?_ low
    refine (sum_le_sum (s := d) (fun _ hi => (height_grows big).trans
      (peak_high (height_pos big).le (mem_filter.mp hi).2))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (peak_pos _ _ _).le)
  rw [sum_const,nsmul_eq_mul,mul_comm (d.card:ℝ),mul_assoc] at w
  exact_mod_cast (le_of_mul_le_mul_left w (by norm_num : (0:ℝ) < 8))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For cap dispersion, it suffices to approximate some small scalar multiple of the Gaussian. Neither a prescribed sign nor a prescribed normalization is needed. -/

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
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {r a ε : ℝ} {g z x y : F}

variable {t k q : ℕ} {big : 6000001 ≤ t} {A : Type} {c : Finset A} {v : A → F}

variable {P : Finset (Rot F)} {f : F → ℝ}

theorem choose_cheap (a : ℝ) (fp : ∀ g, 0 ≤ f g)
    (fi : Integrable f (stdGaussian F)) (small : (∫ g, f g ∂stdGaussian F) ≤ 1/4)
    (le : ∀ i ∈ c, ‖v i‖ ≤ 1) :
    ∃ g, f g ≤ 1 ∧ peakList a c v g ≤ 8*c.card := by
  let m := (c.card:ℝ)+1
  have p : 0 < m := by unfold m; positivity
  let T := fun g => 4*m*f g+peakList a c v g
  have ok : Integrable T (stdGaussian F) :=
    (fi.const_mul (4*m)).add (peakList_integrable _ _ _)
  have low : (∫ g, T g ∂stdGaussian F) < 4*m := by
    unfold T
    rw [integral_add (fi.const_mul _) (peakList_integrable _ _ _),integral_const_mul]
    have e := mul_le_mul_of_nonneg_left small (show 0 ≤ 4*m by positivity)
    unfold m at *
    linarith only [e,peakList_mean a le,Nat.cast_nonneg (α := ℝ) c.card]
  have h : ∃ g, T g < 4*m := by
    by_contra! high
    exact low.not_ge (le_trans (by simp : 4*m ≤ ∫ _g, 4*m ∂stdGaussian F)
      (integral_mono (integrable_const _) ok high))
  obtain ⟨g,l⟩ := h
  unfold T at l
  refine ⟨g,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 4*m by positivity)
    rw [mul_one]
    linarith only [l,peakList_nonneg a c v g]
  · rcases c.eq_empty_or_nonempty with e|e
    · simp [e,peakList]
    have u : (1:ℝ) ≤ c.card := by exact_mod_cast (card_pos.mpr e)
    have z := mul_nonneg (show 0 ≤ 4*m by positivity) (fp g)
    unfold m at l z
    linarith only [l,z,u]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peak_transfer (p : ‖z‖ ≤ 1) (h : testBias t/8 ≤ ⟪y,z⟫)
    (w : ‖y-a • g‖ ≤ testBias t/16) (s : |a| * capHeight t < testBias t/16) :
    capHeight t ≤ |⟪z,g⟫| := by
  have e := (le_abs_self _).trans ((inner_estimate (y-a • g) p).trans w)
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm z g] at e
  by_contra! r
  have v := (le_abs_self (a*⟪z,g⟫)).trans_lt ((abs_mul a _).le.trans_lt
    ((mul_le_mul_of_nonneg_left r.le (abs_nonneg a)).trans_lt s))
  linarith only [h,e,v]

variable [DecidableEq (Rot F)]

def GaussianReach (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (x : F) : Prop :=
  ∃ q, Allowed big k q ∧ ∃ f : F → ℝ, (∀ g, 0 ≤ f g) ∧ Integrable f (stdGaussian F) ∧
    (∫ g, f g ∂stdGaussian F) ≤ 1/4 ∧ ∀ g, f g ≤ 1 →
      ∃ S ∈ P^q, ∃ a : ℝ, ‖S x-a • g‖ ≤ testBias t/16 ∧ |a| * capHeight t < testBias t/16

theorem GaussianReach.disperses (h : GaussianReach big k P x) : Disperses big k P x := by
  obtain ⟨q,r,f,p,i,m,h⟩ := h
  intro A c v le
  obtain ⟨g,e,l⟩ := choose_cheap (capHeight t) p i m le
  obtain ⟨U,b,a,w,s⟩ := h g e
  obtain ⟨d,u,z⟩ := peakList_count big l
  exact ⟨q,r,U,b,d,u,fun j hj x => z j hj (peak_transfer (le j hj) x w s)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A global substitute for the unit Gaussian direction. Clipping at the root mean square radius removes all divisions near the origin. -/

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

def radial (r : ℝ) (g : F) := (max r ‖g‖)⁻¹ • g

omit [InnerProductSpace ℝ F] in
theorem radial_pos (p : 0 < r) (g : F) : 0 < max r ‖g‖ :=
  p.trans_le (le_max_left _ _)

theorem radial_norm (p : 0 < r) (g : F) : ‖radial r g‖ = ‖g‖ / max r ‖g‖ := by
  rw [radial,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (radial_pos p _)).le,div_eq_inv_mul]

theorem radial_small (p : 0 < r) (g : F) : ‖radial r g‖ ≤ 1 := by
  rw [radial_norm p,div_le_one (radial_pos p _)]
  exact le_max_right _ _

theorem radial_rot (r : ℝ) (g : F) (V : Rot F) : radial r (V g) = V (radial r g) := by
  rw [radial,radial,V.norm_map,map_smul]

theorem radial_cont (p : 0 < r) : Continuous (radial (F := F) r) := by
  unfold radial
  exact ((continuous_const.max continuous_norm).inv₀
    (fun g => (radial_pos p g).ne')).smul continuous_id

theorem radial_scale (p : 0 < r) (g : F) : (max r ‖g‖) • radial r g = g := by
  rw [radial,smul_inv_smul₀ (radial_pos p _).ne']

theorem radial_move (p : 0 < r) (g h : F) :
    r * ‖radial r g-radial r h‖ ≤ 2*‖g-h‖ := by
  have b : |max r ‖g‖-max r ‖h‖| ≤ ‖g-h‖ := by
    rw [max_comm r,max_comm r]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  refine (mul_le_mul_of_nonneg_right (le_max_left r ‖g‖) (norm_nonneg _)).trans ?_
  rw [← Real.norm_of_nonneg (radial_pos p g).le,← norm_smul,smul_sub,radial_scale p]
  have t : h-max r ‖g‖ • radial r h = (max r ‖h‖-max r ‖g‖) • radial r h := by
    rw [sub_smul,radial_scale p]
  refine (norm_sub_le_norm_sub_add_norm_sub _ h _).trans ?_
  rw [t,norm_smul,Real.norm_eq_abs,abs_sub_comm,two_mul]
  exact add_le_add le_rfl
    ((mul_le_of_le_one_right (abs_nonneg _) (radial_small p h)).trans b)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Transverse residuals against a clipped direction are contractions, commute with rotations and vary Lipschitzly. The radial inner product is controlled by the discrepancy of the squared radius. -/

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

def away (z x : F) := x - ⟪x,z⟫ • z

theorem away_bound (p : ‖z‖ ≤ 1) (x : F) : ‖away z x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [away,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  linarith only [mul_le_of_le_one_right (sq_nonneg ⟪x,z⟫)
    (pow_le_one₀ (norm_nonneg z) p (n := 2)),sq_nonneg ⟪x,z⟫]

theorem away_lipschitz (p : ‖z‖ ≤ 1) (x y : F) :
    ‖away z x-away z y‖ ≤ ‖x-y‖ := by
  convert away_bound p (x-y) using 2
  rw [away,away,away,inner_sub_left,sub_smul]
  abel

theorem away_rot (z x : F) (V : Rot F) : away (V z) (V x) = V (away z x) := by
  rw [away,away,V.inner_map_map,map_sub,map_smul]

theorem away_axis (p : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (u : ‖y‖ ≤ 1) :
    ‖away z y-away w y‖ ≤ 2*‖z-w‖ := by
  have h : away z y-away w y = ⟪y,w-z⟫ • w + ⟪y,z⟫ • (w-z) := by
    rw [away,away,inner_sub_right,sub_smul,smul_sub]
    abel
  rw [h,norm_sub_rev z,two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,real_inner_comm (w-z) y]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) q).trans (inner_estimate _ u))
    (mul_le_of_le_one_left (norm_nonneg _) ((inner_estimate _ p).trans u))

theorem away_move (p : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (u : ‖y‖ ≤ 1) (x : F) :
    ‖away z x-away w y‖ ≤ ‖x-y‖+2*‖z-w‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (away z y) _).trans
    (add_le_add (away_lipschitz p x y) (away_axis p q u))

theorem away_inner (p : 0 < r) (u : ‖x‖ ≤ 1) (g : F) :
    r * |⟪away (radial r g) x,g⟫| ≤ |‖g‖^2-r^2| := by
  rw [away,radial,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  rcases le_total r ‖g‖ with m|m
  · rw [max_eq_right m]
    have e : 0 < ‖g‖ := p.trans_le m
    have z : ‖g‖⁻¹*⟪x,g⟫ * (‖g‖⁻¹*‖g‖^2) = ⟪x,g⟫ := by field_simp
    rw [z,sub_self,abs_zero,mul_zero]
    exact abs_nonneg _
  · rw [max_eq_left m]
    nth_rw 1 [← abs_of_pos p]
    rw [← abs_mul]
    have e : |⟪x,g⟫| ≤ r := by rw [real_inner_comm]; exact (inner_estimate _ u).trans m
    calc
      _ = |(-⟪x,g⟫/r)*(‖g‖^2-r^2)| := by congr 1; field_simp; ring
      _ ≤ _ := by
        rw [abs_mul,abs_div,abs_neg,abs_of_pos p]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one p).mpr e)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The dimensional margins for the signed Gaussian test. Only the mean squared transverse error and the mean deficit of length enter. -/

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

theorem height_margin (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F) :
    (√(dR F))⁻¹*capHeight t < testBias t/16 := by
  have l : power t 146799 ≤ √(dR F) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,power_mul]
    exact Nat.cast_le.mpr dim
  have r := (power_pos big _).trans_le l
  rw [capHeight,testBias,invPower,inv_mul_lt_iff₀ r,← mul_div_assoc,← div_eq_mul_inv,
    lt_div_iff₀ (by norm_num : (0:ℝ) < 16),lt_div_iff₀ (power_pos big _),mul_right_comm,
    power_mul,mul_comm]
  refine lt_of_lt_of_le ?_ ((power_gain big (by decide : 140370+6425 < 146799)
    (by norm_num : (17:ℝ) ≤ 6000001)).trans l)
  exact mul_lt_mul_of_pos_right (by norm_num) (power_pos big _)

theorem energy_margin (big : 6000001 ≤ t) : invPower t 12880 ≤ (testBias t/32)^2 := by
  rw [testBias,div_pow,sq (invPower t 6425),invPower,invPower,← mul_inv,power_mul,
    le_div_iff₀ (by norm_num : (0:ℝ) < 32^2),mul_comm,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  exact power_gain big (by decide) (by norm_num)

omit [InnerProductSpace ℝ F] in
theorem energy_length (big : 6000001 ≤ t) {x : F} (e : ‖x‖^2 ≤ invPower t 12880) :
    ‖x‖ ≤ testBias t/32 :=
  le_of_sq_le_sq (e.trans (energy_margin big))
    (div_nonneg (test_bias_pos big).le (by norm_num))

def offAxis (g y : F) := away (radial (√(dR F)) g) y

theorem offAxis_small [FiniteDimensional ℝ F] [Nontrivial F] (g y : F) :
    ‖offAxis g y‖ ≤ ‖y‖ :=
  away_bound (radial_small (Real.sqrt_pos.mpr dR_pos) _) _

theorem offAxis_hit (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F)
    (e : ‖x-y‖^2 ≤ invPower t 12880) (z : ‖offAxis g y‖^2 ≤ invPower t 12880) (w : ‖y‖ ≤ 1) :
    ∃ a : ℝ, ‖x-a • g‖ ≤ testBias t/16 ∧ |a| * capHeight t < testBias t/16 := by
  let r := √(dR F)
  have p : 0 < r := by
    apply Real.sqrt_pos.mpr
    exact lt_of_lt_of_le (power_pos big 293598) (Nat.cast_le.mpr dim)
  let a := ⟪y,radial r g⟫*(max r ‖g‖)⁻¹
  refine ⟨a,?_,?_⟩
  · have eq : offAxis g y = y-a • g := by
      unfold a offAxis away radial r
      rw [mul_smul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
    rw [← eq]
    linarith only [energy_length big e,energy_length big z]
  · have v : |a| ≤ r⁻¹ := by
      unfold a
      rw [abs_mul,abs_of_pos (inv_pos.mpr (radial_pos p g))]
      exact (mul_le_of_le_one_left (inv_pos.mpr (radial_pos p g)).le
        ((inner_estimate _ (radial_small p g)).trans w)).trans
          ((inv_le_inv₀ (radial_pos p g) p).mpr (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_right v (height_pos big).le).trans_lt (height_margin big dim)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An orbit mean of almost full length has a nearby supporting atom. The cost of a miss is at most the deficit in squared length. -/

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

def bary (ν : Law F) (x : F) := ν.mean (fun V => V x)

theorem bary_le (ν : Law F) (hx : ‖x‖ ≤ 1) : ‖bary ν x‖ ≤ 1 :=
  mean_norm _ (fun V => (V.norm_map x).le.trans hx)

theorem bary_change (ν : Law F) (x y : F) :
    ν.mean (fun V => ‖V x-y‖^2) = ‖x‖^2 - 2*⟪bary ν x,y⟫ + ‖y‖^2 := by
  have w (V : Rot F) : ‖V x-y‖^2 = ‖x‖^2 + (-2)*⟪V x,y⟫ + ‖y‖^2 := by
    rw [norm_sub_sq_real,V.norm_map]
    ring
  simp_rw [w]
  rw [ν.mean_add,ν.mean_add,ν.factor,ν.mean_const,ν.mean_const,bary,ν.mean_inner]
  ring

theorem bary_hit (ν : Law F) (hx : ‖x‖ = 1) :
    ∃ i ∈ ν.atoms, ‖i.2 x-bary ν x‖^2 ≤ 1-‖bary ν x‖^2 := by
  apply atom_witness (f := fun V => ‖V x-bary ν x‖^2)
  rw [bary_change,real_inner_self_eq_norm_sq,hx]
  linarith

def lossAt (g y : F) := 1 - ‖y‖^2 + ‖offAxis g y‖^2

theorem loss_nonneg (g : F) (e : ‖y‖ ≤ 1) : 0 ≤ lossAt g y :=
  add_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) e)) (sq_nonneg _)

theorem loss_hit (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (eq : y = bary ν x) (low : lossAt g y ≤ invPower t 12880) :
    ∃ i ∈ ν.atoms, ∃ a : ℝ, ‖i.2 x-a • g‖ ≤ testBias t/16 ∧
      |a| * capHeight t < testBias t/16 := by
  obtain ⟨i,h,e⟩ := bary_hit ν hx
  rw [← eq] at e
  have w : ‖y‖ ≤ 1 := eq ▸ bary_le _ hx.le
  unfold lossAt at low
  refine ⟨i,h,offAxis_hit big dim ?_ ?_ w⟩
  · linarith only [e,low,sq_nonneg ‖offAxis g y‖]
  · linarith only [low,pow_le_one₀ (norm_nonneg _) w (n := 2)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A sufficient mean-loss bound for a single Gaussian test, including the exact numerical tolerance. -/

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

omit [MeasurableSpace F] [BorelSpace F] in
theorem offAxis_cont (hf : Continuous f) : Continuous (fun g => offAxis g (f g)) := by
  have e := radial_cont (F := F) (Real.sqrt_pos.mpr (dR_pos (E := F)))
  unfold offAxis away
  exact hf.sub ((hf.inner e).smul e)

omit [MeasurableSpace F] [BorelSpace F] in
theorem loss_le (g : F) (y : F) : lossAt g y ≤ 1 := by
  unfold lossAt
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (offAxis_small g y) 2]

omit [MeasurableSpace F] [BorelSpace F] in
theorem loss_cont (hf : Continuous f) : Continuous (fun g => lossAt g (f g)) := by
  have e := offAxis_cont hf
  unfold lossAt
  fun_prop

theorem loss_integrable (hf : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => lossAt g (f g)) (stdGaussian F) := by
  refine (integrable_const (1:ℝ)).mono' (loss_cont hf).aestronglyMeasurable
    (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (loss_nonneg g (w g))]
  exact loss_le _ _

variable [DecidableEq (Rot F)]

theorem loss_reach (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (h : WeakLaw big k P ν) (f : F → F) (hf : Continuous f)
    (atoms : ∀ g, ∃ μ : Law F, μ.atoms ⊆ ν.atoms ∧ f g = bary μ x)
    (mean : (∫ g, lossAt g (f g) ∂stdGaussian F) ≤ invPower t 12881) :
    GaussianReach big k P x := by
  have w (g) : ‖f g‖ ≤ 1 := by
    obtain ⟨μ,_,e⟩ := atoms g
    rw [e]
    exact bary_le _ hx.le
  obtain ⟨q,a,y⟩ := h.words
  have p := invPower_pos big 12880
  refine ⟨q,a,fun g => lossAt g (f g) / invPower t 12880,
    fun g => div_nonneg (loss_nonneg g (w g)) p.le, (loss_integrable hf w).div_const _,?_,?_⟩
  · rw [integral_div,div_le_div_iff₀ p (by norm_num : (0:ℝ) < 4),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left mean (by norm_num : (0:ℝ) ≤ 4)).trans
      (invPower_gain big (by decide) (by norm_num))
  · intro g l
    obtain ⟨μ,u,e⟩ := atoms g
    obtain ⟨i,r,b⟩ := loss_hit big dim hx e ((div_le_one p).mp l)
    exact ⟨i.2,y i (u r),b⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Rescale the transverse residual before measuring its energy. A small capped loss forces the original pointwise hit at the full angular accuracy. -/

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

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def cappedLoss (t : ℕ) (g y : F) :=
  power t 12880 * (1-‖y‖^2) + ‖radial (invPower t 6440) (offAxis g y)‖^2

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem capped_pos (big : 6000001 ≤ t) (g : F) (w : ‖y‖ ≤ 1) :
    0 ≤ cappedLoss t g y :=
  add_nonneg (mul_nonneg (power_pos big _).le
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) w))) (sq_nonneg _)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem radial_recover (big : 6000001 ≤ t) (g : F) (h : ‖radial (invPower t 6440) g‖^2 < 1) :
    ‖g‖^2 ≤ invPower t 12880 := by
  have p := invPower_pos big 6440
  have a : ‖g‖ ≤ invPower t 6440 := by
    by_contra! e
    rw [radial_norm p,max_eq_right e.le,div_self (p.trans e).ne',one_pow] at h
    exact lt_irrefl _ h
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans_eq ?_
  rw [sq,invPower_mul]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem capped_hit (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (eq : y = bary ν x) (low : cappedLoss t g y ≤ invPower t 1) :
    ∃ i ∈ ν.atoms, ∃ a : ℝ, ‖i.2 x-a • g‖ ≤ testBias t/16 ∧
      |a| * capHeight t < testBias t/16 := by
  obtain ⟨i,h,e⟩ := bary_hit ν hx
  rw [← eq] at e
  have w : ‖y‖ ≤ 1 := eq ▸ bary_le _ hx.le
  have u := low.trans_lt ((invPower_tiny big (by decide : 1 ≤ 1)).trans_lt (by norm_num : (1:ℝ)/6000001 < 1))
  have p := power_pos big 12880
  have q := mul_nonneg p.le (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) w (n := 2)))
  have z := invPower_mono big (by decide : 12880 ≤ 12880)
  unfold cappedLoss at u
  refine ⟨i,h,offAxis_hit big dim (e.trans (le_trans ?_ z))
    ((radial_recover big _ ?_).trans z) w⟩
  · rw [invPower,← one_div,le_div_iff₀ p,mul_comm]
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans u.le)
  · exact lt_of_le_of_lt (le_add_of_nonneg_left q) u

variable [Nontrivial F]

theorem capped_integrable (big : 6000001 ≤ t) (hf : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => cappedLoss t g (f g)) (stdGaussian F) := by
  have a : Continuous (fun g => cappedLoss t g (f g)) := by
    have e := (radial_cont (invPower_pos big 6440)).comp (offAxis_cont hf)
    exact (continuous_const.mul (continuous_const.sub (hf.norm.pow 2))).add (e.norm.pow 2)
  refine (integrable_const (power t 12880+1)).mono' a.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (capped_pos big g (w g))]
  exact add_le_add (mul_le_of_le_one_right (power_pos big _).le (sub_le_self _ (sq_nonneg _)))
    (pow_le_one₀ (norm_nonneg _) (radial_small (invPower_pos big _) _))

variable [DecidableEq (Rot F)]

theorem capped_reach (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (h : WeakLaw big k P ν) (f : F → F) (hf : Continuous f)
    (atoms : ∀ g, ∃ μ : Law F, μ.atoms ⊆ ν.atoms ∧ f g = bary μ x)
    (mean : (∫ g, cappedLoss t g (f g) ∂stdGaussian F) ≤ invPower t 2) :
    GaussianReach big k P x := by
  have w (g) : ‖f g‖ ≤ 1 := by
    obtain ⟨μ,_,e⟩ := atoms g
    rw [e]
    exact bary_le _ hx.le
  obtain ⟨q,a,y⟩ := h.words
  have p := invPower_pos big 1
  refine ⟨q,a,fun g => cappedLoss t g (f g) / invPower t 1,
    fun g => div_nonneg (capped_pos big g (w g)) p.le, (capped_integrable big hf w).div_const _,?_,?_⟩
  · rw [integral_div,div_le_div_iff₀ p (by norm_num : (0:ℝ) < 4),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left mean (by norm_num : (0:ℝ) ≤ 4)).trans
      (invPower_gain big (by decide) (by norm_num))
  · intro g l
    obtain ⟨μ,u,e⟩ := atoms g
    obtain ⟨i,r,b⟩ := capped_hit big dim hx e ((div_le_one p).mp l)
    exact ⟨i.2,y i (u r),b⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
