/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceCap

/-! The number of small caps meeting a fixed point is bounded by summing their centers. Only a one-sided assumption on inner products is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
