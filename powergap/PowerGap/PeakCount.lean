/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianPeak

/-! A simultaneous count for any list of cap axes, with a dimension-free Gaussian expectation per test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000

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
end BGT.Gap.Power.Rotations
