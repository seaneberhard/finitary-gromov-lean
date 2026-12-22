/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Data.Sym.Card
public import PowerGap.IntervalPilotBiasedWord
public import PowerGap.IntervalPilotDiscReturnTail
public import PowerGap.PilotPrelude

/-! An elementary slab translation gives the needed lower bound for small caps, without a formula for spherical volume. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

def capRadius (a : ℝ) := 1+4*a^2

def traceCap (a : ℝ) (u : E) : Set E :=
  Metric.ball (0:E) (capRadius a) ∩ {z | a ≤ ⟪z,u⟫}

theorem cap_radius_ge (a : ℝ) : 1 ≤ capRadius a := by
  unfold capRadius
  linarith only [sq_nonneg a]

theorem unit_cap (p : 0 ≤ a) (x : ‖u‖ = 1) :
    Metric.ball (0:E) 1 ⊆ (traceCap a u ∪ traceCap a (-u)) ∪
      ((fun z => z + (2*a) • u) ⁻¹' traceCap a u) := by
  intro z hz
  have inside := Metric.ball_subset_ball (cap_radius_ge a) hz
  by_cases h : a ≤ ⟪z,u⟫
  · exact Or.inl (Or.inl ⟨inside,h⟩)
  by_cases g : a ≤ ⟪z,-u⟫
  · exact Or.inl (Or.inr ⟨inside,g⟩)
  rw [inner_neg_right] at g
  refine Or.inr ⟨?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    rw [Metric.mem_ball,dist_zero_right] at hz
    apply lt_of_pow_lt_pow_left₀ 2 (zero_le_one.trans (cap_radius_ge a))
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,x,
      mul_one,sq_abs,capRadius]
    have b := mul_le_mul_of_nonneg_left (le_of_not_ge h) p
    nlinarith [norm_nonneg z,sq_nonneg (a^2)]
  change a ≤ ⟪z + (2*a) • u,u⟫
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,x]
  linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_traceCap (a : ℝ) (u : E) : MeasurableSet (traceCap a u) :=
  measurableSet_ball.inter (measurableSet_le measurable_const
    (continuous_id.inner continuous_const).measurable)

variable [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
theorem cap_finite (a : ℝ) (u : E) : μ (traceCap a u) ≠ ⊤ :=
  ne_of_lt ((measure_mono (Set.inter_subset_left (s := Metric.ball (0:E) (capRadius a))
    (t := {z | a ≤ ⟪z,u⟫}))).trans_lt measure_ball_lt_top)

theorem cap_lower (p : 0 ≤ a) (x : ‖u‖ = 1) :
    μ.real (Metric.ball (0:E) 1) ≤ (μ.real (traceCap a u) + μ.real (traceCap a (-u))) +
      μ.real (traceCap a u) := by
  have fr : μ ((fun z => z + (2*a) • u) ⁻¹' traceCap a u) ≠ ⊤ := by
    rw [measure_preimage_add_right]; exact cap_finite _ _ _
  have m := measureReal_mono (μ := μ) (unit_cap p x)
    (measure_union_ne_top (measure_union_ne_top (cap_finite _ _ _) (cap_finite _ _ _)) fr)
  have e := m.trans (measureReal_union_le _ _)
  rw [Measure.real_def _ (_ ⁻¹' _),measure_preimage_add_right] at e
  exact e.trans (add_le_add_left (measureReal_union_le _ _) _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The number of small caps meeting a fixed point is bounded by summing their centers. Only a one-sided assumption on inner products is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

def SmallAngles (s : Finset I) (f : I → E) (θ : ℝ) : Prop :=
  (∀ i ∈ s, ‖f i‖ = 1) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i,f j⟫ ≤ θ

theorem SmallAngles.restrict (h : SmallAngles s f θ) {r : Finset I} (sub : r ⊆ s) :
    SmallAngles r f θ :=
  ⟨fun i hi => h.1 i (sub hi),fun i hi j hj => h.2 i (sub hi) j (sub hj)⟩

theorem SmallAngles.neg (h : SmallAngles s f θ) :
    SmallAngles s (fun i => -f i) θ := by
  refine ⟨fun i hi => by rw [norm_neg,h.1 i hi],?_⟩
  intro i hi j hj ne
  rw [inner_neg_left,inner_neg_right,neg_neg]
  exact h.2 i hi j hj ne

theorem SmallAngles.total (h : SmallAngles s f θ) (p : 0 ≤ θ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card:ℝ) * (1+(s.card:ℝ)*θ) := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine le_trans ?_ (show (∑ _ ∈ s, (1+(s.card:ℝ)*θ)) = _ by
    rw [sum_const,nsmul_eq_mul]).le
  apply sum_le_sum
  intro i hi
  rw [inner_sum]
  calc
    _ ≤ ∑ j ∈ s, ((if i = j then (1:ℝ) else 0) + θ) := by
      refine sum_le_sum fun j hj => ?_
      split
      · next e => rw [← e,real_inner_self_eq_norm_sq,h.1 i hi,one_pow]; linarith
      next ne => rw [zero_add]; exact h.2 i hi j hj ne
    _ = _ := by rw [sum_add_distrib,sum_ite_eq,ite_eq_left hi,sum_const,nsmul_eq_mul]

theorem SmallAngles.overlap (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ)
    (w : ∀ i ∈ s, z ∈ traceCap a (f i)) : (s.card:ℝ) ≤ θ⁻¹ := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [inv_nonneg.mpr p.le]
  have n : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ne
  obtain ⟨i,hi⟩ := ne
  have l := (w i hi).1
  rw [Metric.mem_ball,dist_zero_right,capRadius,b] at l
  have m : ‖z‖ ≤ 2 := by linarith only [l,e]
  have k : (s.card:ℝ)*a ≤ 2*‖∑ j ∈ s, f j‖ := by
    have j := norm_inner_le_norm (𝕜 := ℝ) z (∑ i ∈ s, f i)
    rw [Real.norm_eq_abs] at j
    refine le_trans ?_ (((le_abs_self _).trans j).trans
      (mul_le_mul_of_nonneg_right m (norm_nonneg _)))
    rw [inner_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (w i hi).2
  have y := pow_le_pow_left₀ (mul_nonneg n.le r) k 2
  rw [mul_pow,mul_pow,b] at y
  rw [← one_div,le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ n
  linarith only [y,h.total p.le,n]

theorem SmallAngles.indicator (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) (z : E) :
    ∑ i ∈ s, (traceCap a (f i)).indicator (1 : E → ℝ) z ≤
      (Metric.ball (0:E) (capRadius a)).indicator (fun _ => θ⁻¹) z := by
  classical
  by_cases mem : z ∈ Metric.ball (0:E) (capRadius a)
  · rw [Set.indicator_of_mem mem]
    simp only [Set.indicator_apply,Pi.one_apply,sum_boole]
    exact (h.restrict (filter_subset _ _)).overlap p e r b
      (z := z) (fun _ hi => (mem_filter.mp hi).2)
  rw [Set.indicator_of_notMem mem,sum_eq_zero]
  intro i _
  exact Set.indicator_of_notMem (fun h' : z ∈ traceCap a (f i) => mem h'.1) _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Integrating the overlap estimate gives a finite spherical code bound with explicit constants. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

variable [FiniteDimensional ℝ E]

section
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem SmallAngles.volume (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) :
    ∑ i ∈ s, μ.real (traceCap a (f i)) ≤
      μ.real (Metric.ball (0:E) (capRadius a)) * θ⁻¹ := by
  let g := fun i => (traceCap a (f i)).indicator (1 : E → ℝ)
  let z := (Metric.ball (0:E) (capRadius a)).indicator (fun _ => θ⁻¹)
  have ig (i : I) (_ : i ∈ s) : Integrable (g i) μ :=
    (integrable_indicator_iff (measurable_traceCap _ _)).mpr
      (integrableOn_const (cap_finite μ _ _))
  have iz : Integrable z μ := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have l : (∫ x, ∑ i ∈ s, g i x ∂μ) ≤ ∫ x, z x ∂μ :=
    integral_mono (integrable_finsetSum s ig) iz (h.indicator p e r b)
  rw [integral_finsetSum _ ig] at l
  simpa only [g,z,integral_indicator_one (measurable_traceCap _ _),
    integral_indicator_const _ measurableSet_ball,smul_eq_mul] using l

theorem radius_volume (a : ℝ) :
    μ.real (Metric.ball (0:E) (capRadius a)) =
      (capRadius a)^(finrank ℝ E) * μ.real (Metric.ball (0:E) 1) := by
  have e := μ.addHaar_ball_mul_of_pos (0:E) (zero_lt_one.trans_le (cap_radius_ge a)) 1
  rw [mul_one] at e
  rw [Measure.real_def,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (pow_nonneg (zero_le_one.trans (cap_radius_ge a)) _),Measure.real_def]

theorem SmallAngles.integrated (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) :
    (s.card:ℝ)*μ.real (Metric.ball (0:E) 1) ≤
      3 * (μ.real (Metric.ball (0:E) (capRadius a)) * θ⁻¹) := by
  have v := h.volume μ p e r b
  have w := h.neg.volume μ p e r b
  have m := sum_le_sum (s := s) (fun i hi => cap_lower μ r (h.1 i hi))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at m
  linarith only [v,w,m]
end

theorem SmallAngles.card (h : SmallAngles s f θ) (p : 0 < θ) (e : θ ≤ 1/100) :
    (s.card:ℝ) ≤ 3 * θ⁻¹ * (1+64*θ)^(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let a := 4*√θ
  have b : a^2 = 16*θ := by unfold a; rw [mul_pow,Real.sq_sqrt p.le]; norm_num
  have m := h.integrated μ p e (by positivity) b
  rw [radius_volume,capRadius,b,← mul_assoc (4:ℝ),show (4:ℝ)*16 = 64 by norm_num] at m
  apply le_of_mul_le_mul_right _ (show 0 < μ.real (Metric.ball (0:E) 1) from
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)
  exact m.trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Coordinates for symmetric powers of real unit vectors, including multiplicities. The number of coordinates is a multiset coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}

def pattern (j : Fin k → α) : Sym α k :=
  ⟨(univ : Finset (Fin k)).val.map j, by simp⟩

def monomial (f : α → ℝ) (a : Sym α k) := (a.toMultiset.map f).prod

theorem on_pattern (f : α → ℝ) (j : Fin k → α) :
    monomial f (pattern j) = ∏ i, f (j i) := by
  rw [prod_eq_multiset_prod]
  unfold monomial pattern
  simp only [Sym.coe_mk,Multiset.map_map,Function.comp_def]

variable [Fintype α]

def frequency (a : Sym α k) : ℝ :=
  ((univ : Finset (Fin k → α)).filter fun j => pattern j = a).card

def powers (b : OrthonormalBasis α ℝ E) (x : E) (a : Sym α k) : ℝ :=
  √(frequency a) * monomial (fun i => ⟪x,b i⟫) a

theorem monomial_sum (g : Sym α k → ℝ) :
    ∑ a, frequency a * g a = ∑ j : Fin k → α, g (pattern j) := by
  rw [← sum_fiberwise univ pattern (fun j : Fin k → α => g (pattern j))]
  apply sum_congr rfl
  intro a _
  unfold frequency
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem powers_dot (b : OrthonormalBasis α ℝ E) (x y : E) (k : ℕ) :
    ∑ a : Sym α k, powers b x a * powers b y a = ⟪x,y⟫^k := by
  let p (i : α) := ⟪x,b i⟫
  let q (i : α) := ⟪y,b i⟫
  have prod (a : Sym α k) :
      powers b x a * powers b y a = frequency a * (monomial p a * monomial q a) := by
    unfold powers p q
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by unfold frequency; positivity)]
  simp_rw [prod]
  rw [monomial_sum (fun a : Sym α k => monomial p a * monomial q a)]
  have h := Fintype.prod_sum (ι := Fin k) (κ := fun _ => α) (fun _ i => p i*q i)
  simp only [on_pattern,prod_mul_distrib] at h ⊢
  rw [← h,prod_const,card_univ,Fintype.card_fin]
  congr 1
  rw [← b.sum_inner_mul_inner x y]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun z => p i*z) (real_inner_comm _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A trace argument for the even moments of Gram matrices. The odd moments are nonnegative after summation over all ordered pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}

variable [Fintype α]

theorem gram_swap (v : I → α → ℝ) (s : Finset I) :
    ∑ i ∈ s, ∑ j ∈ s, (∑ a, v i a*v j a)^2 =
      ∑ a, ∑ b, (∑ i ∈ s, v i a*v i b)^2 := by
  simp_rw [sq,sum_mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_rank (v : I → α → ℝ) (s : Finset I)
    (h : ∀ i ∈ s, ∑ a, v i a*v i a = 1) :
    (s.card:ℝ)^2 ≤ (Fintype.card α:ℝ)*∑ i ∈ s, ∑ j ∈ s, (∑ a, v i a*v j a)^2 := by
  rw [gram_swap]
  let w (a : α) := ∑ i ∈ s, v i a*v i a
  have y : ∑ a, w a = (s.card:ℝ) := by
    unfold w
    rw [sum_comm,sum_congr rfl h]
    simp
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1:ℝ)) w
  simp only [one_mul,y,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  refine e.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  exact fun a _ => single_le_sum (f := fun b => (∑ i ∈ s, v i a*v i b)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)

theorem gram_total (v : I → α → ℝ) (s : Finset I) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ a, v i a*v j a := by
  conv_rhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro a _
  simp_rw [← mul_sum,← sum_mul]
  exact mul_self_nonneg _

theorem power_total (b : OrthonormalBasis α ℝ E) (s : Finset I) (f : I → E) (k : ℕ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫^k := by
  simp_rw [← powers_dot b]
  exact gram_total (fun i => powers b (f i)) s

theorem power_rank (b : OrthonormalBasis α ℝ E) (k : ℕ)
    (h : ∀ i ∈ s, ‖f i‖ = 1) :
    (s.card:ℝ)^2 ≤ (Fintype.card (Sym α k):ℝ)*∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫^(2*k) := by
  have r := gram_rank (fun i => (powers b (f i) : Sym α k → ℝ)) s (by
    intro i hi
    rw [powers_dot,real_inner_self_eq_norm_sq,h i hi,one_pow,one_pow])
  simpa only [powers_dot,← pow_mul,mul_comm k 2] using r

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A one-sided symmetric-power bound for spherical codes. The odd moment controls all the large negative inner products simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}

theorem code_pair (k : ℕ) (p : 0 < θ) (le : a ≤ θ) :
    θ*a^(2*k) + a^(2*k+1) ≤ 2*θ*θ^(2*k) := by
  rw [pow_succ, mul_comm (a^(2*k)),← add_mul]
  rcases le_total a (-θ) with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h])
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)).trans (by positivity)
  · have e : a^(2*k) ≤ θ^(2*k) := by
      rw [pow_mul,pow_mul]
      apply pow_le_pow_left₀ (sq_nonneg _)
      nlinarith only [h,le]
    exact mul_le_mul (by linarith only [le]) e
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (by positivity)

theorem SmallAngles.even_sum [Fintype α] (h : SmallAngles s f θ)
    (b : OrthonormalBasis α ℝ E) (k : ℕ) (p : 0 < θ) (q : θ ≤ 1) :
    θ*(∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫^(2*k)) ≤
      (s.card:ℝ)^2 * (2*θ*θ^(2*k)) + (s.card:ℝ)*2 := by
  classical
  refine (le_add_of_nonneg_right (power_total b s f (2*k+1))).trans ?_
  rw [mul_sum,← sum_add_distrib]
  let c := 2*θ*θ^(2*k)
  refine le_trans (b := ∑ _ ∈ s, ((s.card:ℝ)*c+2)) (sum_le_sum ?_) ?_
  · intro i hi
    rw [mul_sum,← sum_add_distrib]
    have e : ∑ j ∈ s, (c + if i = j then (2:ℝ) else 0) = (s.card:ℝ)*c+2 := by
      simp [sum_add_distrib,hi]
    rw [← e]
    apply sum_le_sum
    intro j hj
    by_cases d : i = j
    · subst j
      rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,h.1 i hi,one_pow,one_pow,one_pow,mul_one]
      exact (by linarith only [q] : θ+1 ≤ 2).trans (le_add_of_nonneg_left (by unfold c; positivity))
    · rw [ite_eq_right d,add_zero]
      exact code_pair k p (h.2 i hi j hj d)
  · rw [sum_const,nsmul_eq_mul]
    unfold c
    exact le_of_eq (by ring)

theorem SmallAngles.symmetric_bound [Fintype α] (h : SmallAngles s f θ)
    (b : OrthonormalBasis α ℝ E) (k : ℕ) (p : 0 < θ) (q : θ ≤ 1)
    (size : 4*(Fintype.card (Sym α k):ℝ)*θ^(2*k) ≤ 1) :
    θ*(s.card:ℝ) ≤ 4*(Fintype.card (Sym α k):ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  have a := mul_le_mul_of_nonneg_left (power_rank b k h.1) p.le
  have bnd := mul_le_mul_of_nonneg_left (h.even_sum b k p q)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Sym α k)))
  have small := mul_le_mul_of_nonneg_left size
    (mul_nonneg p.le (sq_nonneg (s.card:ℝ)))
  have cp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  apply le_of_mul_le_mul_left _ cp
  linarith only [a,bnd,small]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Numerical cost of the one-sided code when the ambient real dimension is at most t^600002. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

variable [FiniteDimensional ℝ E]

set_option exponentiation.threshold 1500000
variable {t m n : ℕ}

theorem exp_to_two {x : ℝ} (a : 2*x ≤ (n:ℝ)) : Real.exp x ≤ 2^n := by
  have g : (1:ℝ)/2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith only [a,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg n)])

theorem code_estimate (big : 6000001 ≤ t) (size : m ≤ t^600002) :
    3*(invPower t 33)⁻¹*(1+64*invPower t 33)^m ≤ 2^(t^599972) := by
  have pos := invPower_pos big 33
  have a : (m:ℝ) * invPower t 33 ≤ power t 599969 := by
    rw [invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),power_mul]
    unfold power
    exact_mod_cast size
  have cost : 2*(3*power t 33 + (m:ℝ)*(64*invPower t 33)) ≤ power t 599972 := by
    linarith only [a,power_mono big (by decide : 33 ≤ 599969),
      power_gain big (by decide : 599969 < 599972) (by norm_num : (134:ℝ) ≤ 6000001)]
  refine le_trans ?_ (exp_to_two cost)
  rw [Real.exp_add,Real.exp_nat_mul]
  have b : (1+64*invPower t 33)^m ≤ (Real.exp (64*invPower t 33))^m := by
    apply pow_le_pow_left₀ (by positivity)
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine mul_le_mul ?_ b (by positivity) (Real.exp_pos _).le
  rw [invPower,inv_inv]
  linarith only [Real.add_one_le_exp (3*power t 33)]

theorem SmallAngles.price (big : 6000001 ≤ t) (size : finrank ℝ E ≤ t^600002)
    (h : SmallAngles s f (invPower t 33)) : s.card ≤ 2^(t^599972) := by
  have e := h.card (invPower_pos big _)
    ((invPower_tiny big (by decide)).trans (by norm_num))
  exact_mod_cast e.trans (code_estimate big size)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A binomial estimate turning the rank bound into a logarithmic cost of order dimension times squared angle, up to logarithms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}

theorem weighted_binomial (n k : ℕ) (p : 0 ≤ a) :
    a^k * (n.choose k:ℝ) ≤ Real.exp ((n:ℝ)*a) := by
  rw [Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) n)
  rw [add_pow]
  rcases le_or_gt k n with h|h
  · simpa only [one_pow,mul_one] using
      (single_le_sum (f := fun i => a^i*1^(n-i)*(n.choose i:ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h)))
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]
    exact sum_nonneg fun _ _ => by positivity

theorem small_binomial (n k : ℕ) (two : 2 ≤ k)
    (cheap : 8*(n:ℝ)*θ^2 ≤ (k:ℝ)) :
    4*(n.choose k:ℝ)*θ^(2*k) ≤ 1 := by
  have u := (weighted_binomial n k (by positivity : 0 ≤ 4*θ^2)).trans
    (exp_to_two (by linarith only [cheap] : 2*((n:ℝ)*(4*θ^2)) ≤ (k:ℝ)))
  have l : (4:ℝ) ≤ 2^k :=
    (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) two)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
  rw [mul_one]
  refine le_trans ?_ u
  rw [mul_pow,pow_mul,show (4:ℝ)^k = 2^k*2^k by rw [← mul_pow]; norm_num]
  have v := mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ (2:ℝ)^k*(n.choose k:ℝ)*(θ^2)^k)
  linarith only [v]

theorem SmallAngles.short_price [FiniteDimensional ℝ E] (h : SmallAngles s f θ)
    (p : 0 < θ) (q : θ ≤ 1) (k : ℕ) (two : 2 ≤ k)
    (cheap : 8*((finrank ℝ E + k - 1:ℕ):ℝ)*θ^2 ≤ (k:ℝ)) :
    θ*(s.card:ℝ) ≤ 4*((finrank ℝ E + k - 1:ℕ).choose k:ℝ) := by
  have a := h.symmetric_bound (stdOrthonormalBasis ℝ E) k p q
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at a
  exact a (small_binomial _ _ two cheap)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Explicit integer parameters for the one-sided tensor bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}

set_option exponentiation.threshold 1500000
variable {t d i j : ℕ}

theorem code_choose_cost (big : 6000001 ≤ t) (hi : i ≤ 600000)
    (hj : j ≤ 600000) (size : d ≤ t^600000) :
    4*t^i*(d+t^j-1).choose (t^j) ≤ 2^(t^(j+3)) := by
  have tp : 0 < t := by omega
  have n : d+t^j-1 ≤ 4*t^600000 := by
    have := Nat.pow_le_pow_right tp hj
    omega
  have lim : 4*t^600000 ≤ 2^(t^2) := by
    calc
      _ ≤ t*t^600000 := Nat.mul_le_mul_right _ (by omega)
      _ = t^600001 := (pow_succ' _ _).symm
      _ ≤ (2^t)^600001 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ 2^(t^2) := by
        rw [← pow_mul,sq]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left t (by omega : 600001 ≤ t))
  calc
    _ ≤ 2^(t^2) * (2^(t^2))^(t^j) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp hi)).trans lim)
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (n.trans lim) _))
    _ = 2^(t^2 * (t^j+1)) := by rw [pow_mul,pow_succ' (2^(t^2)) (t^j)]
    _ ≤ _ := by
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [show j+3 = 2+(j+1) by omega,pow_add,pow_succ t j]
      refine Nat.mul_le_mul_left _ ?_
      have h : 0 < t^j := pow_pos tp j
      have := Nat.mul_le_mul_left (t^j) (by omega : 2 ≤ t)
      omega

theorem SmallAngles.power_price [FiniteDimensional ℝ E] (big : 6000001 ≤ t)
    (size : finrank ℝ E ≤ t^600000) (h : SmallAngles s f (invPower t i))
    (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 600001) :
    s.card ≤ 2^(t^(j+3)) := by
  have tp : 0 < t := by omega
  let d := finrank ℝ E
  have p := invPower_pos big i
  have cheap : 8*((d+t^j-1:ℕ):ℝ)*invPower t i^2 ≤ power t j := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),
      power_mul,room]
    have a : 8*(d+t^j-1) ≤ t^600001 := by
      refine le_trans (b := 16*t^600000) ?_ ?_
      · have := Nat.pow_le_pow_right tp (show j ≤ 600000 by omega)
        unfold d
        omega
      · rw [pow_succ' t 600000]
        exact Nat.mul_le_mul_right _ (by omega)
    unfold power
    exact_mod_cast a
  have two := (by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)
  have e := h.short_price p ((invPower_tiny big hi).trans (by norm_num)) (t^j) two cheap
  rw [invPower,mul_comm,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),
    mul_right_comm] at e
  unfold power at e
  have a : s.card ≤ 4*t^i*(finrank ℝ E+t^j-1).choose (t^j) := by exact_mod_cast e
  exact a.trans (code_choose_cost big (by omega) (by omega) size)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A one-sided code in a d by n rectangle has logarithmic size proportional to d at fixed n and angle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}


set_option exponentiation.threshold 1500000
variable {t d m i j : ℕ}

theorem angular_rectangle_cost (big : 6000001 ≤ t) (hi : i ≤ 600002)
    (hj : j ≤ 300001) (dim : d ≤ t^300001) (dp : 0 < d) (size : m ≤ d*t^300001) :
    4*t^i*(m+d*t^j-1).choose (d*t^j) ≤ 2^(d*t^(j+3)) := by
  have tp : 0 < t := by omega
  have n : m+d*t^j-1 ≤ 4*t^600002 := by
    have h : d*t^300001 ≤ t^600002 :=
      (Nat.mul_le_mul_right _ dim).trans_eq (pow_add t 300001 300001).symm
    have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp hj)
    omega
  have lim : 4*t^600002 ≤ 2^(t^2) := by
    calc
      _ ≤ t*t^600002 := Nat.mul_le_mul_right _ (by omega)
      _ = t^600003 := (pow_succ' _ _).symm
      _ ≤ (2^(t-2))^600003 := by
        apply Nat.pow_le_pow_left
        rw [show t-2=t-3+1 by omega,pow_succ']
        have := Nat.lt_two_pow_self (n := t-3)
        omega
      _ ≤ 2^(t^2) := by
        rw [← pow_mul,sq]
        apply Nat.pow_le_pow_right (by decide)
        refine (Nat.mul_le_mul_left (t-2) (show 600003 ≤ t+2 by omega)).trans ?_
        have ht : t-2+2=t := by omega
        nlinarith
  calc
    _ ≤ 2^(t^2) * (2^(t^2))^(d*t^j) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp hi)).trans lim)
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (n.trans lim) _))
    _ = 2^(t^2 * (d*t^j+1)) := by rw [pow_mul 2 (t^2),pow_succ' (2^(t^2)) (d*t^j)]
    _ ≤ _ := by
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [show j+3 = 2+(j+1) by omega,pow_add,pow_succ t j,
        mul_left_comm d,← mul_assoc d]
      refine Nat.mul_le_mul_left _ ?_
      have h : 0 < d*t^j := Nat.mul_pos dp (pow_pos tp j)
      have := Nat.mul_le_mul_left (d*t^j) (by omega : 2 ≤ t)
      omega

theorem SmallAngles.rectangle_price [FiniteDimensional ℝ E] (big : 6000001 ≤ t)
    (dim : d ≤ t^300001) (dp : 0 < d) (size : finrank ℝ E ≤ d*t^300001)
    (h : SmallAngles s f (invPower t i)) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (room : j+(i+i) = 300002) :
    s.card ≤ 2^(d*t^(j+3)) := by
  have tp : 0 < t := by omega
  have p := invPower_pos big i
  have cheap : 8*((finrank ℝ E+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(finrank ℝ E+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add,room,pow_succ' t 300001,mul_left_comm]
      refine le_trans (b := 16*(d*t^300001)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp (show j ≤ 300001 by omega))
        omega
      · exact Nat.mul_le_mul_right _ (by omega)
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  have e := h.short_price p ((invPower_tiny big hi).trans (by norm_num)) _ two cheap
  rw [invPower,mul_comm,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),
    mul_right_comm] at e
  unfold power at e
  have a : s.card ≤ 4*t^i*(finrank ℝ E+d*t^j-1).choose (d*t^j) := by exact_mod_cast e
  exact a.trans (angular_rectangle_cost big (by omega) (by omega) dim dp size)


end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A large part of the diameter price can be retained with a fixed positive inner product against one center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

variable [FiniteDimensional ℝ E]

set_option exponentiation.threshold 1500000
variable {t m n : ℕ}

theorem angle_net {d : ℕ} (big : 6000001 ≤ t) (dim : d ≤ t^300001)
    (dp : 0 < d) (size : finrank ℝ E ≤ d*t^300001)
    (h : ∀ i ∈ s, ‖f i‖ = 1) :
    ∃ r ⊆ s, r.card ≤ 2^(d*t^287395) ∧
      ∀ i ∈ s, ∃ j ∈ r, invPower t 6305 ≤ ⟪f j,f i⟫ := by
  let x := 2-2*invPower t 6305
  have p : 0 ≤ x := by
    unfold x
    linarith only [invPower_tiny big (by decide : 1 ≤ 6305)]
  obtain ⟨r,hr,apart,close⟩ := net_exists s f (Real.sqrt_nonneg x)
  have code : SmallAngles r f (invPower t 6305) := by
    refine ⟨fun i hi => h i (hr hi),?_⟩
    intro i hi j hj ne
    have a := pow_le_pow_left₀ (Real.sqrt_nonneg x) (apart i hi j hj ne).le 2
    rw [Real.sq_sqrt p,norm_sub_sq_real,h i (hr hi),h j (hr hj)] at a
    unfold x at a
    linarith
  refine ⟨r,hr,code.rectangle_price (j := 287392) big dim dp size (by decide) (by decide) (by decide),?_⟩
  intro i hi
  obtain ⟨j,hj,d⟩ := close i hi
  refine ⟨j,hj,?_⟩
  rw [norm_sub_rev] at d
  have a := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [Real.sq_sqrt p,norm_sub_sq_real,h i hi,h j (hr hj)] at a
  unfold x at a
  linarith

variable [Finite I] {F : Type} [NormedAddCommGroup F]

theorem angle_cluster {d : ℕ} (big : 6000001 ≤ t) (dim : d ≤ t^300001)
    (dp : 0 < d) (size : finrank ℝ E ≤ d*t^300001)
    (h : ∀ i ∈ s, ‖f i‖ = 1) (ne : s.Nonempty) (A : I → F) (ρ : ℝ) :
    ∃ r ⊆ s, ∃ j ∈ s, cost s A ρ ≤ 2^(d*t^287395)*cost r A ρ ∧
      ∀ i ∈ r, invPower t 6305 ≤ ⟪f j,f i⟫ := by
  classical
  obtain ⟨b,hb,c,v⟩ := angle_net big dim dp size h
  have ex (i : I) : ∃ j, i ∈ s → j ∈ b ∧ invPower t 6305 ≤ ⟪f j,f i⟫ := by
    by_cases u : i ∈ s
    · obtain ⟨j,hj,w⟩ := v i u
      exact ⟨j,fun _ => ⟨hj,w⟩⟩
    exact ⟨i,fun z => (u z).elim⟩
  choose g hg using ex
  obtain ⟨l,injl⟩ := number_labels I
  obtain ⟨r,sub,⟨i,hi⟩,p,m⟩ := select_color (fun k => l (g k)) s A ρ ne
  have k : (s.image (fun k => l (g k))).card ≤ 2^(d*t^287395) := by
    refine (card_le_card (t := b.image l) ?_).trans (card_image_le.trans c)
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (hg z hz).1
  refine ⟨r,sub,g i,hb (hg i (sub hi)).1,p.trans (Nat.mul_le_mul_right _ k),?_⟩
  intro j hj
  rw [injl (m i hi j hj)]
  exact (hg j (sub hj)).2

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Right singular projection from a trace bound, with the exact tradeoff between operator error and dimension. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

theorem tail_op (p : 0 ≤ ε) (a : ‖adjoint X*X*Pᗮ.starProjection‖ ≤ ε^2) :
    ‖X*Pᗮ.starProjection‖ ≤ ε := by
  apply le_of_sq_le_sq _ p
  rw [← norm_gram,transpose_mul,proj_adj,← mul_assoc,mul_assoc Pᗮ.starProjection,
    mul_assoc Pᗮ.starProjection]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans a)

theorem singular_cut (X : E →L[ℝ] E) (p : 0 ≤ ε) :
    ∃ P : Submodule ℝ E, dR P*ε^2 ≤ realTr (adjoint X*X) ∧
      ‖X*Pᗮ.starProjection‖ ≤ ε := by
  classical
  obtain ⟨b,a,h,n⟩ := gram_diagonal (Y := X)
  let r := univ.filter (fun i => ε^2 < a i)
  refine ⟨axis b r,?_,tail_op p ?_⟩
  · rw [dR,axis_rank,realTr_basis b,← nsmul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ i ∈ r, a i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, a i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => n i)
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [h.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
          Orthonormal.norm_eq_one b.orthonormal,one_pow,mul_one]
  apply diagonal_bound b b _ (fun i => if i ∈ r then 0 else a i) _ (sq_nonneg _)
  · intro i
    split
    · exact ⟨le_rfl,sq_nonneg _⟩
    next u => exact ⟨n i,le_of_not_gt fun k => u (mem_filter.mpr ⟨mem_univ _,k⟩)⟩
  intro i
  change (adjoint X*X) ((axis b r)ᗮ.starProjection (b i)) = _
  rw [starProjection_orthogonal_val,axis_proj,map_sub,map_smul,h.eval]
  split <;> simp

theorem small_singular {k : ℕ} (p : 0 < ε)
    (r : realTr (adjoint X*X) ≤ (k:ℝ)*ε^2) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ k ∧ ‖X*Pᗮ.starProjection‖ ≤ ε := by
  obtain ⟨P,h,b⟩ := singular_cut X p.le
  have a := le_of_mul_le_mul_right (h.trans r) (pow_pos p 2)
  unfold dR at a
  exact ⟨P,by exact_mod_cast a,b⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pad the leading singular subspace to a common dimension. A pair of rectangular contraction balls then parametrizes all the retained operators. -/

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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {r : ℕ}

theorem embed_axes (le : finrank ℝ E ≤ finrank ℝ F) : Nonempty (E →ₗᵢ[ℝ] F) := by
  let a := (univ : Finset (Fin (finrank ℝ E))).map (Fin.castLEEmb le)
  let Q := axis (stdOrthonormalBasis ℝ F) a
  have m : finrank ℝ Q = finrank ℝ E := by
    unfold Q a
    rw [axis_rank,card_map,card_univ,Fintype.card_fin]
  let g := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ Q) (finCongr m.symm)
  exact ⟨Q.subtypeₗᵢ.comp g.toLinearIsometry⟩

theorem project_factors (le : finrank ℝ P ≤ finrank ℝ F) :
    ∃ (A : F →L[ℝ] E) (B : E →L[ℝ] F), ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ A.comp B = P.starProjection := by
  obtain ⟨u⟩ := embed_axes le
  have h := u.norm_toContinuousLinearMap_le
  refine ⟨P.subtypeL.comp (adjoint u.toContinuousLinearMap),
    u.toContinuousLinearMap.comp P.orthogonalProjectionOnto,?_,?_,?_⟩
  · refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) P.subtypeₗᵢ.norm_toContinuousLinearMap_le).trans h
  · exact (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h).trans P.orthogonalProjectionOnto_norm_le)
  rw [comp_assoc,← comp_assoc (adjoint u.toContinuousLinearMap),u.adjoint_comp_self]
  rfl

theorem singular_factors (p : 0 < ε) (b : ‖X‖ ≤ 2)
    (a : realTr (adjoint X*X) ≤ (r:ℝ)*ε^2) :
    ∃ (A : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (B : E →L[ℝ] EuclideanSpace ℝ (Fin r)),
      ‖A‖ ≤ 2 ∧ ‖B‖ ≤ 1 ∧ ‖X-A.comp B‖ ≤ ε := by
  obtain ⟨P,m,c⟩ := small_singular p a
  obtain ⟨A,B,f,g,e⟩ := project_factors (F := EuclideanSpace ℝ (Fin r))
    (m.trans_eq finrank_euclideanSpace_fin.symm)
  refine ⟨X.comp A,B,(opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) f).trans b),g,?_⟩
  rw [comp_assoc,e]
  change ‖X-X*P.starProjection‖ ≤ ε
  rw [Submodule.starProjection_orthogonal,mul_sub] at c
  exact c

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
