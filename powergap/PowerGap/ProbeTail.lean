/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeFourth
public import PowerGap.GaussianPeak

/-! A row-by-row Gaussian tail bound for a field that may depend on the sampled vector. -/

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
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

open Submodule
variable {Q T : Submodule ℝ F}

theorem exponential_pad (big : 6000001 ≤ t) : power t 300000 * exp 8 ≤ exp (2*power t 2) := by
  have a : (t:ℝ) ≤ exp t := by linarith only [Real.add_one_le_exp (t:ℝ)]
  unfold power
  rw [Nat.cast_pow,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) a _)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have m : (6000001:ℝ) ≤ t := by exact_mod_cast big
  norm_num only [Nat.cast_ofNat]
  nlinarith only [m,mul_le_mul_of_nonneg_right m (Nat.cast_nonneg t)]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem probe_tail (big : 6000001 ≤ t) (g z : F) (l : power t 2 ≤ |⟪z,g⟫|) :
    ⟪z,g⟫^2 ≤ invPower t 300000*peak 4 z g := by
  rw [invPower,le_inv_mul_iff₀ (power_pos big _)]
  let u := |⟪z,g⟫|
  have a : ⟪z,g⟫^2 ≤ exp (2*u) := by
    rw [two_mul,exp_add,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by change u ≤ exp u; linarith only [Real.add_one_le_exp u]) 2
  have b := (exponential_pad big).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)))
  unfold peak
  rw [le_div_iff₀ (exp_pos _),show (4:ℝ)^2/2 = 8 by norm_num]
  refine le_trans (b := exp (4*u)) ?_ ?_
  · rw [show (4:ℝ)*u=2*u+2*u by ring,exp_add]
    have v := mul_le_mul a b (mul_nonneg (power_pos big _).le (exp_pos _).le) (exp_pos _).le
    linarith only [v]
  · unfold u
    rcases le_total 0 ⟪z,g⟫ with p|p
    · rw [abs_of_nonneg p]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos p,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem tail_product (big : 6000001 ≤ t) (g z : F) (ap : 0 ≤ a) (al : a ≤ 1) :
    a*⟪z,g⟫^2 ≤ power t 4*a + invPower t 300000*peak 4 z g := by
  rcases le_total |⟪z,g⟫| (power t 2) with lo|hi
  · have h := pow_le_pow_left₀ (abs_nonneg _) lo 2
    rw [sq_abs,power_pow] at h
    rw [mul_comm a]
    exact (mul_le_mul_of_nonneg_right h ap).trans
      (le_add_of_nonneg_right (mul_nonneg (invPower_pos big _).le (peak_pos _ _ _).le))
  · exact (mul_le_of_le_one_left (sq_nonneg _) al).trans ((probe_tail big _ _ hi).trans
      (le_add_of_nonneg_left (mul_nonneg (power_pos big _).le ap)))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem row_tail (big : 6000001 ≤ t) (g y : F) (ap : 0 ≤ a) (al : a ≤ 1) :
    a*⟪y,g⟫^2 ≤ ‖y‖^2*(power t 4*a + invPower t 300000*peak 4 (‖y‖⁻¹ • y) g) := by
  have v := mul_le_mul_of_nonneg_left (tail_product big g (‖y‖⁻¹ • y) ap al) (sq_nonneg ‖y‖)
  refine le_trans (le_of_eq ?_) v
  by_cases h : y = 0
  · simp [h]
  rw [mul_left_comm _ a,← mul_pow,← real_inner_smul_left,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

def rowCharge (t : ℕ) (f : F → F) (y g : F) :=
  ‖y‖^2*(power t 4*‖f g‖^2 + invPower t 300000*peak 4 (‖y‖⁻¹ • y) g)

theorem row_integrable (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (y : F) :
    Integrable (rowCharge t f y) (stdGaussian F) :=
  (int_add ((meanSq_int c b).const_mul (power t 4))
    ((peak_integrable 4 (‖y‖⁻¹ • y)).const_mul (invPower t 300000))).const_mul _

theorem row_mean (big : 6000001 ≤ t) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (y : F) :
    (∫ g, rowCharge t f y g ∂stdGaussian F) ≤
      ‖y‖^2*(power t 4*meanSq f + invPower t 300000*2) := by
  have n : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    by_cases h : y = 0
    · simp [h]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h)]
  unfold rowCharge
  rw [integral_const_mul,integral_add ((meanSq_int c b).const_mul _)
    ((peak_integrable _ _).const_mul _),integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (peak_mean _ n) (invPower_pos big _).le)) (sq_nonneg _)

theorem probe_tail_estimate (big : 6000001 ≤ t) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (X : F →L[ℝ] F) :
    probeSq f X ≤ ‖vec X‖^2*(power t 4*meanSq f + invPower t 300000*2) := by
  let e := stdOrthonormalBasis ℝ F
  let y (i) := adjoint X (e i)
  have v (g : F) : ⟪f g,X g⟫^2 ≤ ∑ i, rowCharge t f (y i) g := by
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (f g) (X g)) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at a
    rw [← parseval_real e (X g),mul_sum] at a
    refine a.trans (sum_le_sum fun i _ => ?_)
    have h := row_tail big g (y i) (sq_nonneg ‖f g‖) (pow_le_one₀ (norm_nonneg _) (b g))
    rw [show ⟪y i,g⟫=⟪e i,X g⟫ by exact adjoint_inner_left _ _ _] at h
    exact h
  refine (integral_mono (probe_int c b X)
    (integrable_finsetSum univ (fun i _ => row_integrable c b (y i))) v).trans ?_
  rw [integral_finsetSum univ (fun i _ => row_integrable c b (y i))]
  refine (sum_le_sum (s := univ) (fun i _ => row_mean big c b (y i))).trans_eq ?_
  rw [← Finset.sum_mul]
  unfold y
  rw [← vec_norm,vec_adjoint]

theorem probe_tight {i j : ℕ} (big : 6000001 ≤ t) (room : 4+(i+1) ≤ j) (top : i+1 ≤ 300000)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (e : meanSq f ≤ invPower t j)
    (m : ‖vec X‖ ≤ 8) :
    probeSq f X ≤ invPower t i := by
  have p := (mul_le_mul_of_nonneg_left e (power_pos big 4).le).trans (power_inv_bound big room)
  have a : power t 4*meanSq f+invPower t 300000*2 ≤ 3*invPower t (i+1) := by
    linarith only [p,invPower_mono big top]
  have z := invPower_pos big (i+1)
  refine (probe_tail_estimate big c b X).trans
    ((mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) m 2) (by positivity)).trans ?_))
  linarith only [invPower_gain big (by omega : i < i+1)
    (by norm_num : (192:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations
