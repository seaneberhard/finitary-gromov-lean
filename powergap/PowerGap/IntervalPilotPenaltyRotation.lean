/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotMeanPenalty
public import PowerGap.PilotPrelude

/-! Polynomial rewards and penalties fit the comparison of the weak word law. The full squared exponential oscillation is absorbed by the additive error. -/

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

def temp (t : ℕ) := power t 900000

theorem temp_pos (big : 6000001 ≤ t) : 0 < temp t := power_pos big _

theorem temp_one (big : 6000001 ≤ t) : 1 ≤ temp t := power_one big _

theorem temp_le (big : 6000001 ≤ t) (j : ℕ) (l : 3 ≤ j) :
    temp t ≤ tower t j := polynomial_le_tower big (by decide) _ l

theorem temp_dim (dim : m ≤ t^300000) :
    (m:ℝ)^3 ≤ temp t := by
  refine (pow_le_pow_left₀ (by positivity) (Nat.cast_le (α := ℝ) |>.mpr dim) _).trans ?_
  rw [← Nat.cast_pow,← pow_mul]
  exact le_rfl

theorem exp_half_bound : exp (1/2) ≤ 2 := by
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).trans (by norm_num)

theorem temp_fee (big : 6000001 ≤ t) : exp (4*temp t^2) ≤ tower t 2400000 := by
  have f : 8*temp t^2 ≤ power t 2400000 := by
    rw [temp,sq,power_mul]
    exact power_gain big (by decide) (by norm_num)
  refine (exp_le_exp.mpr (show 4*temp t^2 ≤ power t 2400000*(1/2) by linarith only [f])).trans ?_
  rw [power,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_bound _

theorem temp_dust (big : 6000001 ≤ t) (k : ℕ) :
    dust big k*exp (2*temp t^2) ≤ slack big k 100*exp (-(2*temp t^2)) := by
  rw [dust,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (slack_pos _ _ _).le
  rw [inv_mul_le_iff₀ (tower_pos _ _),Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),← Real.exp_add]
  convert temp_fee big using 2
  ring

theorem temp_change (big : 6000001 ≤ t) (k : ℕ) :
    3*temp t^2*(weak big).δ k ≤ slack big k 100/2 := by
  have g : 6*temp t^2 ≤ tower t 100 := by
    have h : 6 ≤ tower t 90 := (by norm_num : (6:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine (mul_le_mul h (pow_le_pow_left₀ (temp_pos big).le (temp_le big 90 (by decide)) 2)
      (sq_nonneg _) (tower_pos _ _).le).trans ?_
    rw [← pow_succ']
    exact tower_raise big (by decide) (by omega)
  rw [slack]
  linarith only [mul_le_mul_of_nonneg_left g (weak_delta big k).le]

theorem exp_tiny {x y ε : ℝ} (p : 0 ≤ ε) (l : ε ≤ 1) (h : x-y ≤ ε/2) :
    exp x ≤ (1+ε)*exp y := by
  rw [← div_le_iff₀ (exp_pos _),← Real.exp_sub]
  refine ((exp_le_exp.mpr h).trans (Real.exp_bound_div_one_sub_of_interval
    (by linarith) (by linarith))).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-ε/2)]
  nlinarith

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Uniform bounds on the reward and the operator Lipschitz constant, with the additive cost of each exponential tilt. -/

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

omit [DecidableEq (Rot F)] in
theorem utility_abs (lp : 0 < L) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ L) (g : F) (U : Rot F) :
    |utility L x (reward L g) M U| ≤ 2*L^2 := by
  have u := (U.norm_map _).le.trans p
  have a : |⟪U x,reward L g⟫| ≤ L := by
    rw [real_inner_comm]
    exact (inner_estimate _ u).trans (reward_norm lp g)
  have r := (abs_sub _ _).trans (add_le_add a ((dyad_test u M).trans b))
  rw [utility,abs_mul,abs_of_pos lp]
  exact (mul_le_mul_of_nonneg_left r lp.le).trans_eq (by ring)

omit [DecidableEq (Rot F)] in
theorem image_close (p : ‖x‖ ≤ 1) (l : ‖op U-op V‖ ≤ δ) : ‖U x-V x‖ ≤ δ :=
  ((op U-op V).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) p).trans l)

omit [DecidableEq (Rot F)] in
theorem dyad_close (p : ‖x‖ ≤ 1) (l : ‖op U-op V‖ ≤ δ) :
    ‖dyad (U x)-dyad (V x)‖ ≤ 2*δ :=
  (dyad_sub ((U.norm_map _).le.trans p) ((V.norm_map _).le.trans p)).trans
    (mul_le_mul_of_nonneg_left (image_close p l) (by norm_num))

omit [DecidableEq (Rot F)] in
theorem utility_move (lp : 0 < L) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ L) (g : F)
    (l : ‖op U-op V‖ ≤ δ) :
    utility L x (reward L g) M U-utility L x (reward L g) M V ≤ 3*L^2*δ := by
  have a := (norm_inner_le_norm (𝕜 := ℝ) (U x-V x) (reward L g)).trans
    (mul_le_mul (image_close p l) (reward_norm lp g) (norm_nonneg _) ((norm_nonneg _).trans l))
  have c := (norm_inner_le_norm (𝕜 := ℝ) (dyad (U x)-dyad (V x)) M).trans
    (mul_le_mul (dyad_close p l) b (norm_nonneg _)
      ((norm_nonneg _).trans (dyad_close p l)))
  rw [Real.norm_eq_abs,inner_sub_left] at a c
  unfold utility
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp a).2 lp.le,
    mul_le_mul_of_nonneg_left (abs_le.mp c).1 lp.le]

theorem WeakLaw.weight (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t) (g : F) :
    TiltBound (fun V => exp (utility (temp t) x (reward (temp t) g) M V))
      ((weak big).δ k) (slack big k 100) (dust big k)
      (exp (-(2*temp t^2))) (exp (2*temp t^2)) := by
  have r := temp_pos big
  refine ⟨exp_pos _,fun U => exp_le_exp.mpr (abs_le.mp (utility_abs r p b g U)).1,
    fun U => exp_le_exp.mpr (abs_le.mp (utility_abs r p b g U)).2,?_,temp_dust big k⟩
  intro U V d
  exact exp_tiny (slack_pos _ _ _).le (weak_tiny _ _ a.index (by decide))
    ((utility_move r p b g d).trans (temp_change _ _))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The two tilted moments commute approximately with the rotation letters when the penalty is rotated along with the input. -/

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

omit [DecidableEq (Rot F)] in
theorem utility_rot (L : ℝ) (x g : F) (M : F ⊗[ℝ] F) (V U : Rot F) :
    utility L x (reward L (V g)) (adRot V M) (V*U) =
      utility L x (reward L g) M U := by
  change L*(⟪V (U x),reward L (V g)⟫-⟪dyad (V (U x)),adRot V M⟫) = _
  rw [reward_rot,V.inner_map_map,dyad_rot,(adRot V).inner_map_map]
  rfl

omit [DecidableEq (Rot F)] [FiniteDimensional ℝ F] in
theorem tilted_observable (ν : Law F) (V : Rot F) (A : Rot E) (W : Rot F → ℝ)
    (f : Rot F → E) (comm : ∀ U, f (V*U) = A (f U)) :
    ν.tilt W (Rotations.shift V f) = A (ν.tilt W f) := by
  simp only [Law.tilt,Law.mean,Rotations.shift,comm,map_smul,map_sum]

theorem slack_delta (big : 6000001 ≤ t) (k : ℕ) : 2*(weak big).δ k ≤ slack big k 100 := by
  rw [slack,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_trans (by norm_num) (tower_big big 100 (by decide))) (weak_delta big k).le

theorem WeakLaw.transfer (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (g : F) (v : V ∈ P) (A : Rot E) (f : Rot F → E) (comm : ∀ U, f (V*U) = A (f U))
    (n : ∀ U, ‖f U‖ ≤ 1)
    (step : ∀ U Y, ‖op U-op Y‖ ≤ (weak big).δ k → ‖f U-f Y‖ ≤ 2*(weak big).δ k) :
    ‖A ((posterior ν (temp t) x (reward (temp t) g) M).mean f)-
      (posterior ν (temp t) x (reward (temp t) (V g)) (adRot V M)).mean f‖ ≤
      68*slack big k 100 := by
  have w := a.weight p (((adRot V).norm_map _).le.trans b) (V g)
  have h := w.tilt_shift a.compares (slack_pos _ _ _).le
    (weak_tiny _ _ a.index (by decide)) v (a.symmetric V v) f n
    (fun U Y e => (step U Y e).trans (slack_delta big k))
  unfold posterior
  rw [gibbs_mean,gibbs_mean,← tilted_observable ν V A _ f comm]
  have y : Rotations.shift V (fun U => exp (utility (temp t) x
      (reward (temp t) (V g)) (adRot V M) U)) =
      (fun U => exp (utility (temp t) x (reward (temp t) g) M U)) := by
    funext U
    rw [Rotations.shift,utility_rot]
  rw [y] at h
  exact h

theorem WeakLaw.field_shift (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (g : F) (v : V ∈ P) :
    ‖V (fieldAt ν (temp t) x M g)-fieldAt ν (temp t) x (adRot V M) (V g)‖ ≤
      68*slack big k 100 :=
  a.transfer p b g v V (fun U => U x) (fun _ => rfl) (fun U => (U.norm_map _).le.trans p)
    (fun _ _ e => (image_close p e).trans (le_mul_of_one_le_left (weak_delta big k).le
      (by norm_num)))

theorem WeakLaw.matrix_shift (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (g : F) (v : V ∈ P) :
    ‖adRot V (matrixAt ν (temp t) x M g)-matrixAt ν (temp t) x (adRot V M) (V g)‖ ≤
      68*slack big k 100 :=
  a.transfer p b g v (adRot V) (fun U => dyad (U x)) (fun U => dyad_rot V (U x))
    (fun U => dyad_le ((U.norm_map _).le.trans p)) (fun _ _ e => dyad_close p e)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Rotation invariance of the Gaussian turns the pointwise moment estimate into a uniform bound for the conjugated penalty. -/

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

omit [DecidableEq (Rot F)] in
theorem rotate_gaussian (V : Rot F) : MeasurePreserving V (stdGaussian F) (stdGaussian F) :=
  ⟨V.continuous.measurable,stdGaussian_map V⟩

omit [DecidableEq (Rot F)] in
theorem rotate_average (V : Rot F) (f : F → E) :
    (∫ g, f (V g) ∂stdGaussian F) = ∫ g, f g ∂stdGaussian F :=
  (rotate_gaussian V).integral_comp V.toMeasurableEquiv.measurableEmbedding f

omit [DecidableEq (Rot F)] in
theorem average_motion [CompleteSpace E] (V : Rot F) (A : Rot E) {f h : F → E}
    (p : Integrable f (stdGaussian F)) (q : Integrable h (stdGaussian F))
    (le : ∀ g, ‖A (f g)-h (V g)‖ ≤ δ) :
    ‖A (∫ g, f g ∂stdGaussian F) - ∫ g, h g ∂stdGaussian F‖ ≤ δ := by
  have a : Integrable (fun g => A (f g)) (stdGaussian F) :=
    (op A).integrable_comp p
  have b := ((rotate_gaussian V).integrable_comp q.aestronglyMeasurable).mpr q
  have z := integral_difference a b le
  have s : (∫ g, A (f g) ∂stdGaussian F) = A (∫ g, f g ∂stdGaussian F) :=
    A.toLinearIsometry.integral_comp_comm _
  rw [← s,← rotate_average V h]
  exact z

theorem WeakLaw.interim_shift (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (v : V ∈ P) :
    ‖adRot V (interim ν (temp t) x M)-interim ν (temp t) x (adRot V M)‖ ≤
      68*slack big k 100 :=
  average_motion V (adRot V) (matrix_int ν (temp_pos big) p M)
    (matrix_int ν (temp_pos big) p _) (fun g => a.matrix_shift p b g v)

theorem WeakLaw.mixture_shift (a : WeakLaw big k P ν) (e : OrthonormalBasis I ℝ F)
    (b : ‖M‖ ≤ temp t) (v : V ∈ P) :
    ‖adRot V (mixture e ν (temp t) M)-mixture e ν (temp t) (adRot V M)‖ ≤
      68*slack big k 100 := by
  rw [mixture,mixture,vAvg_map,vAvg_sub]
  exact vAvg_le (fun i => a.interim_shift (e.orthonormal.norm_eq_one i).le b v)

theorem WeakLaw.penalty_shift (a : WeakLaw big k P ν)
    (fix : correction e ν (temp t) M = M) (v : V ∈ P) :
    ‖M-adRot V M‖ ≤ temp t * (68*slack big k 100) := by
  have lp := temp_pos big
  refine (penalty_move e lp fix _).trans ?_
  have b := a.mixture_shift e (penalty_norm e lp fix) v
  rw [norm_sub_rev]
  have u : adRot V M = temp t • adRot V (mixture e ν (temp t) M) := by
    calc
      _ = adRot V (correction e ν (temp t) M) := congrArg _ fix.symm
      _ = _ := by rw [correction,map_smul]
  conv_lhs => arg 1; lhs; rw [u]
  rw [correction,← smul_sub,norm_smul,Real.norm_of_nonneg lp.le]
  exact mul_le_mul_of_nonneg_left b lp.le

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First and second Euclidean moments with the exact normalization of the standard Gaussian used throughout. -/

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

theorem gaussLp (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (m : ℕ) :
    MemLp id (m : ENNReal) (stdGaussian F) :=
  IsGaussian.memLp_id _ _ (by simp)

theorem gaussPow (m : ℕ) : Integrable (fun g : F => ‖g‖^m) (stdGaussian F) := by
  by_cases e : m = 0
  · simp [e]
  exact (gaussLp F m).integrable_norm_pow e

theorem gaussNorm : Integrable (fun g : F => ‖g‖) (stdGaussian F) := by
  simpa using (gaussPow (F := F) 1)

theorem gauss_pair (x y : F) :
    (∫ g, ⟪x,g⟫*⟪y,g⟫ ∂stdGaussian F) = ⟪x,y⟫ := by
  have e := covarianceBilin_apply (IsGaussian.memLp_id (stdGaussian F) 2 (by simp)) x y
  simp only [covarianceBilin_stdGaussian,id_eq,integral_id_stdGaussian,sub_zero] at e
  exact e.symm.trans (innerSL_apply_apply ℝ x y)

theorem gauss_sq (x : F) :
    (∫ g, ⟪x,g⟫^2 ∂stdGaussian F) = ‖x‖^2 := by
  simp_rw [sq]
  rw [gauss_pair,real_inner_self_eq_norm_sq,sq]

theorem gauss_coord_int (x : F) : Integrable (fun g => ⟪x,g⟫^2) (stdGaussian F) := by
  refine ((gaussPow (F := F) 2).const_mul (‖x‖^2)).mono'
    (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) x g) 2

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem parseval_real (x : F) : ∑ i, ⟪e i,x⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact (sum_congr rfl fun i _ => by rw [sq,real_inner_comm (e i) x]).trans
    (e.sum_inner_mul_inner x x)

theorem gaussNormSq :
    (∫ g : F, ‖g‖^2 ∂stdGaussian F) = dR F := by
  let e := stdOrthonormalBasis ℝ F
  simp_rw [← parseval_real e]
  rw [integral_finsetSum univ (fun i _ => gauss_coord_int (e i))]
  simp [gauss_sq,e.orthonormal.norm_eq_one,dR]

theorem gaussNorm_le [Nontrivial F] :
    (∫ g : F, ‖g‖ ∂stdGaussian F) ≤ dR F := by
  have h := integral_mono (gaussNorm (F := F))
    (((gaussPow (F := F) 2).add (integrable_const (1:ℝ))).div_const 2)
    (show ∀ g : F, ‖g‖ ≤ (‖g‖^2+1)/2 from fun g => by nlinarith [sq_nonneg (‖g‖-1)])
  simp only [Pi.add_apply] at h
  rw [integral_div,integral_add (gaussPow _) (integrable_const _),gaussNormSq,integral_const,
    probReal_univ,one_smul] at h
  have p : 1 ≤ dR F := by unfold dR; exact_mod_cast (finrank_pos (R := ℝ) (M := F))
  linarith only [h,p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The untilted second moment, averaged over any orthonormal basis, is exactly scalar. The tilted second moment pays for its deviation through the penalty. -/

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

omit [MeasurableSpace F] [BorelSpace F] in
theorem basis_dyads : ∑ i, dyad (e i) = vec (1 : F →L[ℝ] F) := by
  apply mat_injective
  rw [map_sum,mat_vec]
  ext v
  rw [_root_.sum_apply]
  simp only [dyad,mat_pure,InnerProductSpace.rankOne_apply]
  exact e.sum_repr' v

omit [MeasurableSpace F] [BorelSpace F] in
theorem rotated_dyads (U : Rot F) :
    ∑ i, dyad (U (e i)) = vec (1 : F →L[ℝ] F) := by
  simpa only [OrthonormalBasis.map_apply] using basis_dyads (e.map U)

omit [MeasurableSpace F] [BorelSpace F] in
theorem basis_moment (ν : Law F) : ∑ i, second ν (e i) = vec (1 : F →L[ℝ] F) := by
  unfold second Law.mean
  rw [sum_comm]
  simp only [← Finset.smul_sum,rotated_dyads,← sum_smul,ν.total,one_smul]

omit [MeasurableSpace F] [BorelSpace F] in
theorem basis_prior (ν : Law F) (M : F ⊗[ℝ] F) :
    (univ.expect fun i => ⟪second ν (e i),M⟫) =
      ⟪vec (1 : F →L[ℝ] F),M⟫ / dR F := by
  refine (vAvg_inner (fun i => second ν (e i)) M).symm.trans ?_
  rw [vAvg,basis_moment,dR,finrank_eq_card_basis e.toBasis]
  exact (real_inner_smul_left _ _ _).trans (div_eq_inv_mul _ _).symm

variable [Nontrivial F]

theorem interim_upper (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    ⟪interim ν L x M,M⟫ ≤ ⟪second ν x,M⟫ + 2*dR F := by
  rw [interim_inner ν lp p]
  have a : Integrable (fun g : F => 2*‖g‖) (stdGaussian F) := gaussNorm.const_mul _
  refine (integral_mono ((matrix_int ν lp p M).inner_const M)
    ((integrable_const ⟪second ν x,M⟫).add a) (fun g => ?_)).trans ?_
  · exact (utility_advantage ν lp p (reward L g) M).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (reward_le lp g) (by norm_num)))
  · simp only [Pi.add_apply,integral_add (integrable_const _) a,
      integral_const,probReal_univ,one_smul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left gaussNorm_le (by norm_num))

theorem mixture_upper [Nonempty I] (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) :
    ⟪mixture e ν L M,M⟫ ≤ ⟪vec (1 : F →L[ℝ] F),M⟫ / dR F + 2*dR F := by
  rw [mixture,vAvg_inner,← basis_prior e ν]
  have v := expect_le_expect (s := univ) (fun i _ =>
    interim_upper ν lp (e.orthonormal.norm_eq_one i).le M)
  rw [expect_add_distrib,Fintype.expect_const] at v
  exact v

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! At the fixed point the averaged second moment has Hilbert-Schmidt distance at most two over the dimension from the normalized identity. -/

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

theorem balance_distance {d : ℝ} (dp : 0 < d) (large : d^3 ≤ L)
    (j c : E) (sz : ‖j‖^2 = d) (tr : ⟪c,j⟫ = 1)
    (upper : ⟪c,L • c⟫ ≤ ⟪j,L • c⟫ / d + 2*d) :
    ‖c-d⁻¹ • j‖ ≤ 2/d := by
  have lp : 0 < L := (pow_pos dp _).trans_le large
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm c j,tr,mul_one] at upper
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,real_inner_smul_right,tr,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sz]
  have v : ‖c‖^2 ≤ d⁻¹+2/d^2 := by
    apply le_of_mul_le_mul_left _ lp
    refine upper.trans ?_
    rw [mul_add,← div_eq_mul_inv]
    apply add_le_add le_rfl
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [large]
  field_simp at v ⊢
  linarith only [v]

variable [Nontrivial F]

theorem mixture_shape (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M) :
    ‖mixture e ν L M-(dR F)⁻¹ • vec (1 : F →L[ℝ] F)‖ ≤ 2/dR F := by
  refine balance_distance dR_pos large _ _ vec_id_sq (mixture_id e ν lp M) ?_
  have a : L • mixture e ν L M = M := fix
  rw [a]
  exact mixture_upper e ν lp M

theorem balance_axis {d : ℝ} (c j z : E)
    (near : ‖c-d⁻¹ • j‖ ≤ 2/d) (p : ‖z‖ ≤ 1) (ev : ⟪z,j⟫ = 1) :
    ⟪c,z⟫ ≤ 3/d := by
  have h := (le_abs_self _).trans ((inner_estimate _ p).trans near)
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm z j,ev,mul_one] at h
  rw [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem mixture_axis (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M)
    (p : ‖z‖ = 1) : ⟪mixture e ν L M,dyad z⟫ ≤ 3/dR F :=
  balance_axis _ _ _ (mixture_shape e lp large fix) (dyad_le p.le)
    ((dyad_id _).trans (by rw [p,one_pow]))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control the squared transverse component in a fixed direction by a conditional second moment and a Gaussian coordinate. -/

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

variable [Nontrivial F]

omit [Nontrivial F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem bary_sq (ν : Law F) (x z : F) : ⟪bary ν x,z⟫^2 ≤ ⟪second ν x,dyad z⟫ := by
  rw [second_test]
  let a := ⟪bary ν x,z⟫
  have u := mean_mono ν (W := fun V => 2*a*⟪V x,z⟫-a^2) (Z := fun V => ⟪V x,z⟫^2)
    (fun V => by linarith only [sq_nonneg (⟪V x,z⟫-a)])
  rw [mean_sub,ν.factor,ν.mean_const,← ν.mean_inner] at u
  unfold a bary at *
  linarith only [u]

omit [MeasurableSpace F] [BorelSpace F] in
theorem radial_sq (g z : F) : ⟪radial (√(dR F)) g,z⟫^2 ≤ ⟪z,g⟫^2 / dR F := by
  have p : 0 < dR F := dR_pos
  have s := radial_pos (Real.sqrt_pos.mpr p) g
  rw [radial,real_inner_smul_left,real_inner_comm z g,mul_pow,inv_pow,← div_eq_inv_mul]
  refine div_le_div_of_nonneg_left (sq_nonneg _) p ?_
  exact (Real.sq_sqrt p.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)

omit [MeasurableSpace F] [BorelSpace F] in
theorem offAxis_sq (g z : F) (p : ‖y‖ ≤ 1) :
    ⟪offAxis g y,z⟫^2 ≤ 2*⟪y,z⟫^2 + 2*(⟪z,g⟫^2/dR F) := by
  let w := radial (√(dR F)) g
  have q : |⟪y,w⟫| ≤ 1 := (inner_estimate _ (radial_small
    (Real.sqrt_pos.mpr (dR_pos (E := F))) g)).trans p
  have h : (⟪y,w⟫*⟪w,z⟫)^2 ≤ ⟪z,g⟫^2/dR F := by
    rw [mul_pow,← sq_abs ⟪y,w⟫]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) q)).trans (radial_sq _ _)
  change ⟪y-⟪y,w⟫ • w,z⟫^2 ≤ _
  rw [inner_sub_left,real_inner_smul_left]
  linarith only [h,sq_nonneg (⟪y,z⟫+⟪y,w⟫*⟪w,z⟫)]

def transverse (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F) (g : F) :=
  offAxis g (fieldAt ν L x M g)

omit [MeasurableSpace F] [BorelSpace F] in
theorem transverse_le (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g : F) :
    ‖transverse ν L x M g‖ ≤ 1 :=
  (offAxis_small _ _).trans (response_le _ _ _ _ p)

omit [MeasurableSpace F] [BorelSpace F] in
theorem transverse_cont (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    Continuous (transverse ν L x M) :=
  offAxis_cont (field_fit ν lp p M).1

omit [MeasurableSpace F] [BorelSpace F] in
theorem transverse_sq (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g z : F) :
    ⟪transverse ν L x M g,z⟫^2 ≤
      2*⟪matrixAt ν L x M g,dyad z⟫ + 2*(⟪z,g⟫^2/dR F) :=
  (offAxis_sq g z (response_le ν L M (reward L g) p)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (bary_sq _ _ _) (by norm_num)) le_rfl)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Second moments as Hilbert tensors. A unit-ball valued continuous map needs no integrability assumption beyond continuity. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common covariance bound for the transverse residuals, averaged over the chosen input basis. The constant is eight with clipping at the root mean square radius. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Removing the rotated penalty costs only a polynomial factor in the error. This gives uniform approximate equivariance of the transverse field on the whole input space. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end
