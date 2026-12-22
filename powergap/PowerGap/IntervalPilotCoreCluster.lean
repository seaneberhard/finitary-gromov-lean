/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotMaxPower
public import PowerGap.IntervalPilotMixedEntry
public import PowerGap.IntervalPilotRadiusVariation
public import PowerGap.IntervalPilotRectangularFactors
public import PowerGap.IntervalPilotScaledRoom
public import PowerGap.IntervalPilotTraceCost
public import PowerGap.PilotPrelude

/-! Room in the skew-probe estimates. The auxiliary scaling tests a skew matrix with operator norm at most t to the power minus 137000. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 3600000
variable {t a b i j k l : ℕ} {x y c d : ℝ}

theorem power_pow (t i j : ℕ) : (power t i)^j = power t (i*j) := by
  simp only [power,← Nat.cast_pow,pow_mul]

theorem invPower_pow (t i j : ℕ) : (invPower t i)^j = invPower t (i*j) := by
  rw [invPower,invPower,inv_pow,power_pow]

theorem power_inv_bound (big : 6000001 ≤ t) (le : i+k ≤ j) :
    power t i*invPower t j ≤ invPower t k := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,power_mul]
  exact power_mono big le

theorem power_inv_gain (big : 6000001 ≤ t) (le : i+k < j) (b : c ≤ 6000001) :
    c*power t i*invPower t j ≤ invPower t k := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,mul_assoc,power_mul]
  exact power_gain big le b

theorem invPower_one (big : 6000001 ≤ t) (i : ℕ) : invPower t i ≤ 1 :=
  (inv_le_one₀ (power_pos big i)).mpr (power_one big _)

theorem skew_scale (big : 6000001 ≤ t) (p : 0 ≤ x) (u : x ≤ invPower t 137000) :
    (power t 60000*x)^2 ≤ invPower t 154000 := by
  have n := power_pos big 60000
  refine (pow_le_pow_left₀ (mul_nonneg n.le p)
    ((mul_le_mul_of_nonneg_left u n.le).trans
      (power_inv_bound big (by decide : 60000+77000 ≤ 137000))) 2).trans ?_
  rw [invPower_pow]

theorem skew_room (big : 6000001 ≤ t) (dim : d ≤ power t 300000)
    (test : (power t 60000)^2*x ≤ 1280+18*(invPower t 154000)^2*d) :
    x ≤ invPower t 119999 := by
  have m : (invPower t 154000)^2*d ≤ 1 := by
    rw [mul_comm,invPower_pow]
    have u := mul_le_mul_of_nonneg_right dim (invPower_pos big (154000*2)).le
    exact u.trans ((power_inv_bound big (by decide : 300000+0 ≤ 154000*2)).trans
      (invPower_one big _))
  rw [power_pow,mul_comm (power _ _)] at test
  have a : x*power t (60000*2) ≤ 1298 := by linarith only [m,test]
  exact ((le_div_iff₀ (power_pos big _)).mpr a).trans
    ((div_eq_mul_inv _ _).le.trans (invPower_gain big (by decide) (by norm_num)))

theorem clip_room (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 300000) :
    d*(d+2)/temp t^2 ≤ invPower t 119999 := by
  have z : d+2 ≤ power t 300001 := by
    linarith only [dim,power_one big 300000,power_gain big
      (by decide : 300000 < 300001) (by norm_num : (3:ℝ) ≤ 6000001)]
  rw [temp,power_pow,div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul dim z (by positivity) (power_pos big _).le)
    (invPower_pos big _).le).trans ?_
  rw [power_mul]
  exact power_inv_bound big (by decide)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Linear probes of a Gaussian field. The transverse component is tested against the identity and a skew probe before discarding its exceptional directions. -/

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

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

def probeSq (f : F → F) (X : F →L[ℝ] F) := ∫ g, ⟪f g,X g⟫^2 ∂stdGaussian F

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem probe_point (X : F →L[ℝ] F) (g : F) (p : ‖y‖ ≤ 1) :
    ⟪y,X g⟫^2 ≤ ‖X‖^2*‖g‖^2 := by
  rw [← sq_abs,← mul_pow,real_inner_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) ((inner_estimate _ p).trans (X.le_opNorm _)) _

theorem probe_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (X : F →L[ℝ] F) :
    Integrable (fun g => ⟪f g,X g⟫^2) (stdGaussian F) := by
  refine ((gaussPow 2).const_mul (‖X‖^2)).mono' (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact probe_point _ _ (b _)

omit [BorelSpace F] in
theorem probe_smul (f : F → F) (X : F →L[ℝ] F) (r : ℝ) :
    probeSq f (r • X) = r^2 * probeSq f X := by
  simp only [probeSq,smul_apply,real_inner_smul_right,mul_pow,integral_const_mul]

theorem probe_le (b : ∀ g, ‖f g‖ ≤ 1) (X : F →L[ℝ] F) :
    probeSq f X ≤ ‖X‖^2*dR F := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((gaussPow 2).const_mul (‖X‖^2)) (.of_forall fun g => probe_point X _ (b g))).trans ?_
  rw [integral_const_mul,gaussNormSq]

theorem probe_add (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (X Y : F →L[ℝ] F) :
    probeSq f (X+Y) ≤ 2*(probeSq f X+probeSq f Y) := by
  have a := probe_int c b X
  have y := probe_int c b Y
  refine (integral_mono (probe_int c b _) ((int_add a y).const_mul 2) fun g => ?_).trans ?_
  · simp only [add_apply,inner_add_right]
    linarith only [sq_nonneg (⟪f g,X g⟫-⟪f g,Y g⟫)]
  · rw [integral_const_mul,integral_add a y]
    exact le_rfl

theorem transverse_probe_id [Nontrivial F] (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    probeSq (transverse ν L x M) 1 ≤ 2 := by
  have d : 0 < dR F := dR_pos
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((gauss_radius_var_int (F := F)).div_const (dR F)) (.of_forall fun g => ?_)).trans ?_
  · change ⟪transverse ν L x M g,g⟫^2 ≤ (‖g‖^2-dR F)^2/dR F
    have e := pow_le_pow_left₀ (by positivity) (away_inner (Real.sqrt_pos.mpr d)
      (response_le ν L M (reward L g) p) g) 2
    rw [mul_pow,Real.sq_sqrt d.le,sq_abs,sq_abs,mul_comm] at e
    exact (le_div_iff₀ d).mpr e
  · rw [integral_div,gauss_radius_var,mul_div_cancel_right₀ _ d.ne']

omit [MeasurableSpace F] [BorelSpace F] in
theorem away_skew (sk : adjoint X = -X) (g y : F) :
    ⟪offAxis g y,X g⟫ = ⟪y,X g⟫ := by
  rw [offAxis,away,inner_sub_left,real_inner_smul_left,radial,real_inner_smul_left,
    skew_inner_zero sk]
  ring

omit [BorelSpace F] in
theorem transverse_probe_skew (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F)
    (sk : adjoint X = -X) :
    probeSq (transverse ν L x M) X = probeSq (fieldAt ν L x M) X := by
  simp only [probeSq,transverse,away_skew sk]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Clipping the reward is inexpensive in the square of a linear probe. A bounded probe needs only the fourth moment of the Gaussian radius. -/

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

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem probe_clip_point (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) (p : ‖x‖ ≤ 1)
    (m : ‖X‖ ≤ 1) (g : F) :
    ⟪fieldAt ν L x M g,X g⟫^2 ≤ ⟪response ν L x M g,X g⟫^2+‖g‖^4/L^2 := by
  rcases le_total ‖g‖ L with q|q
  · rw [fieldAt,Function.comp_apply,reward_eq lp q]
    exact le_add_of_nonneg_right (by positivity)
  · refine (probe_point X g (response_le ν L M (reward L g) p)).trans
      ((mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) m)).trans
      (le_add_of_nonneg_of_le (sq_nonneg _) ?_))
    rw [le_div_iff₀ (by positivity),show ‖g‖^4 = ‖g‖^2*‖g‖^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le q _) (sq_nonneg _)

theorem probe_clip (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) (p : ‖x‖ ≤ 1) (m : ‖X‖ ≤ 1) :
    probeSq (fieldAt ν L x M) X ≤ probeSq (response ν L x M) X + dR F*(dR F+2)/L^2 := by
  have a := probe_int (response_cont ν lp.le p M) (fun g => response_le ν L M g p) X
  have b := (gaussPow (F := F) 4).div_const (L^2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (int_add a b) (.of_forall (probe_clip_point ν lp M p m))).trans ?_
  rw [integral_add a b,integral_div,gauss_radius_four]
  exact le_rfl

theorem response_skew [Nontrivial F] (ν : Law F) (lp : 0 < L)
    (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (sk : adjoint X = -X) (sm : (s*‖X‖)^2 ≤ a) (q : a < 1) :
    s^2 * probeSq (response ν L x M) X ≤ 1280+18*a^2*dR F := by
  rw [← probe_smul]
  apply skew_estimate (response_cont ν lp.le p M) (fun g => response_le ν L M g p)
    (potential_cont ν lp p M) (potential_plane ν lp x M) _ _ q
  · rw [map_smul,sk,smul_neg]
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_pow]
    exact sm

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A skew probe cannot detect a large component of the uncut transverse field, even though the field may depend on its input. -/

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

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

theorem transverse_skew_small [Nontrivial F] (big : 6000001 ≤ t)
    (dim : finrank ℝ F ≤ t^300000) (ν : Law F) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (sk : adjoint X = -X) (b : ‖X‖ ≤ invPower t 137000) :
    probeSq (transverse ν (temp t) x M) X ≤ invPower t 119998 := by
  have d : dR F ≤ power t 300000 := Nat.cast_le.mpr dim
  have j := response_skew ν (temp_pos big) p M sk (skew_scale big (norm_nonneg _) b)
    ((invPower_tiny big (by decide)).trans_lt (by norm_num))
  rw [transverse_probe_skew ν _ _ _ sk]
  refine (probe_clip ν (temp_pos big) M p (b.trans (invPower_one big _))).trans ?_
  exact (add_le_add (skew_room big d j) (clip_room big (dR_nonneg F) d)).trans
    ((two_mul _).symm.le.trans (invPower_gain big (by decide) (by norm_num)))

theorem transverse_scalar_small [Nontrivial F] (big : 6000001 ≤ t)
    (ν : Law F) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (b : |s| ≤ invPower t 137000) :
    probeSq (transverse ν (temp t) x M) (s • 1) ≤ invPower t 119998 := by
  rw [probe_smul,mul_comm,← sq_abs]
  refine (mul_le_mul (transverse_probe_id ν _ p M)
    (pow_le_pow_left₀ (abs_nonneg _) b _) (sq_nonneg _) (by norm_num)).trans ?_
  rw [invPower_pow]
  exact invPower_gain big (by decide) (by norm_num)

theorem transverse_sum_small [Nontrivial F] (big : 6000001 ≤ t)
    (dim : finrank ℝ F ≤ t^300000) (ν : Law F) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (sk : adjoint X = -X) (b : ‖X‖ ≤ invPower t 137000) (a : |s| ≤ invPower t 137000) :
    probeSq (transverse ν (temp t) x M) (s • 1 + X) ≤ invPower t 119997 := by
  refine (probe_add (transverse_cont ν (temp_pos big) p M)
    (transverse_le ν _ p M) _ _).trans ?_
  linarith only [transverse_skew_small big dim ν p M sk b,transverse_scalar_small big ν p M a,
    invPower_gain big (by decide : 119997 < 119998) (by norm_num : (4:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The fourth moment of a Gaussian vector under an arbitrary linear map is controlled by its Hilbert–Schmidt norm alone. -/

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

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

open Submodule
variable {Q T : Submodule ℝ F}

omit [MeasurableSpace F] [BorelSpace F] in
theorem vec_adjoint (X : F →L[ℝ] F) : ‖vec (adjoint X)‖ = ‖vec X‖ := by
  rw [← mat_vec X,← mat_swap,vec_mat,vec_mat]
  exact (commIsometry ℝ F F).norm_map _

omit [MeasurableSpace F] [BorelSpace F] in
theorem vec_left_contraction (b : ‖X‖ ≤ 1) (Y : F →L[ℝ] F) :
    ‖vec (X*Y)‖ ≤ ‖vec Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  let e := stdOrthonormalBasis ℝ F
  rw [vec_norm e,vec_norm e]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((X.le_opNorm (Y (e i))).trans (mul_le_of_le_one_left (norm_nonneg _) b)) _

omit [MeasurableSpace F] [BorelSpace F] in
theorem vec_right_contraction (X : F →L[ℝ] F) (b : ‖Y‖ ≤ 1) :
    ‖vec (X*Y)‖ ≤ ‖vec X‖ := by
  rw [← vec_adjoint,transpose_mul]
  exact (vec_left_contraction ((adjoint.norm_map Y).le.trans b) _).trans_eq (vec_adjoint X)

theorem wick_two_le (x y : F) :
    (∫ g, ⟪x,g⟫^2*⟪y,g⟫^2 ∂stdGaussian F) ≤ 3*(‖x‖^2*‖y‖^2) := by
  have v := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) x y) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at v
  rw [wick_two]
  linarith only [v]

theorem map_four_int (X : F →L[ℝ] F) :
    Integrable (fun g => ‖X g‖^4) (stdGaussian F) := by
  refine ((gaussPow 4).const_mul (‖X‖^4)).mono' (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) _

theorem map_four (X : F →L[ℝ] F) :
    (∫ g, ‖X g‖^4 ∂stdGaussian F) ≤ 3*‖vec X‖^4 := by
  let e := stdOrthonormalBasis ℝ F
  let y (i) := adjoint X (e i)
  have eq (g : F) : ‖X g‖^4 = ∑ i, ∑ j, ⟪y i,g⟫^2*⟪y j,g⟫^2 := by
    simp_rw [← Finset.mul_sum,← Finset.sum_mul,y,adjoint_inner_left,parseval_real]
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => wick_two_int _ _))]
  refine (sum_le_sum (fun i _ => ?_)).trans
    (show ∑ i, ∑ j, 3*(‖y i‖^2*‖y j‖^2) ≤ 3*‖vec X‖^4 from ?_)
  · rw [integral_finsetSum _ (fun j _ => wick_two_int _ _)]
    exact sum_le_sum fun j _ => wick_two_le _ _
  · simp_rw [← Finset.mul_sum,← Finset.sum_mul,y,← vec_norm,vec_adjoint]
    exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The Hilbert–Schmidt cost on and off a small exceptional subspace. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


theorem NearOn.energy (a : NearOn V 1 r η) (nn : 0 ≤ η) :
    ‖vec (op V-1)‖^2 ≤ 8*r + 2*finrank ℝ E*η^2 := by
  obtain ⟨P,g,p⟩ := a
  have h : ‖(op V-1)*Pᗮ.starProjection‖ ≤ η := by
    apply opNorm_le_bound _ nn
    intro x
    refine (p _ (Pᗮ.starProjection_apply_mem x)).trans ?_
    exact mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) nn
  have t : ‖Pᗮ.starProjection * adjoint (op V-1)‖ ≤ η := by
    rwa [← adjoint.norm_map,transpose_mul,proj_adj,adjoint_adjoint]
  have g' : (finrank ℝ P:ℝ) ≤ r := by exact_mod_cast g
  have i : ‖op V-1‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (by simpa only [map_one] using norm_op (1 : Rot E))).trans_eq
      (by norm_num))
  rw [← vec_adjoint]
  apply (project_sq P _).trans
  apply add_le_add
  · rw [adjoint.norm_map]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left g' (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) i 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) t 2) (by positivity)

variable [Nontrivial E]

theorem NearOn.arc (s : ScalarList J K) (p : EarlyOrbit D J H 1 V) (b : Early D J ε θ)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 ≤ η) (room : 8/H ≤ η^2)
    (hi : 1/100 < bias J V) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ NearOn V (scaleMatrix J u) r η := by
  have f := b.flat s nn tiny (by omega) (p.initial (by decide)) hi
  obtain ⟨u,X,h⟩ := flat_mean s p.central f ph nn tiny
  obtain ⟨P,g,v⟩ := flat_singular s h few pos room
  refine ⟨u,h.unit,P,g,?_⟩
  intro x hx
  have w := ((op V-scaleMatrix J u)*Pᗮ.starProjection).le_opNorm x
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx] at w
  exact w.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Short products remain close to a scalar. The scalar is fixed by testing one vector outside both exceptional subspaces. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [DecidableEq (Rot E)]

def CoreAccess (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ) (C : Finset (Rot E)) :=
  ∀ k ≤ m, ∀ V ∈ C^k, EarlyOrbit D J H 1 V

def CoreGuard (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ)
    (S : Finset I) (R : I → Rot E) :=
  ∃ C : Finset (Rot E), (∀ i ∈ S, ∀ j ∈ S, (R i)⁻¹ * R j ∈ C) ∧ CoreAccess D J H m C

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.subset (p : CoreAccess D J H m C) {A : Finset (Rot E)} (sub : A ⊆ C) :
    CoreAccess D J H m A :=
  fun k hk V hV => p k hk V (pow_subset_pow_left sub hV)

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.one (p : CoreAccess D J H m C) (pm : 0 < m) (v : V ∈ C) :
    EarlyOrbit D J H 1 V := p 1 pm V (by rwa [pow_one])

variable [Nontrivial E]
theorem CoreAccess.words (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 ≤ η) (room : 8/H ≤ η^2)
    (dim : 4*r < finrank ℝ E)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η))
    (le : k ≤ m) (w : V ∈ C^k) :
    1/100 < bias J V ∧ NearOn V 1 r (5*k*η) := by
  induction k generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    subst V
    refine ⟨?_,⊥,by simp,?_⟩
    · simp only [bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
      norm_num
    intro x _
    simp
  | succ k ih =>
    rw [pow_succ] at w
    obtain ⟨U,u,V,v,rfl⟩ := mem_mul.mp w
    have pk := p k (by omega) U u
    have pv := p.one (by omega) v
    obtain ⟨x,j⟩ := ih (by omega) u
    have hi := bias_step s nn tiny (b.upper U (pk.mem (by decide) ph) x)
      (b.upper V (pv.mem (by decide) ph) (base V v).1)
    have g := p (k+1) le (U*V) (by rw [pow_succ]; exact mul_mem_mul u v)
    obtain ⟨z,_,q⟩ := NearOn.arc s g b ph nn tiny few pos room hi
    refine ⟨hi,?_⟩
    rw [Nat.cast_succ,show 5*((k:ℝ)+1)*η = (5*(k:ℝ)*η+3*η)+2*η by ring]
    exact (j.mult (base V v).2).realign q s (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A descent by midpoints, keeping the distance to the identity bounded after arbitrary continuations. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


def blend (A B : E →L[ℝ] E) := ((1:ℝ)/2) • (A+B)

theorem blend_energy (A B : E →L[ℝ] E) :
    ‖vec (blend A B)‖^2 + ‖vec (A-B)‖^2/4 = (‖vec A‖^2+‖vec B‖^2)/2 := by
  rw [blend,vec_smul,vec_add,vec_sub,norm_smul,Real.norm_of_nonneg (by norm_num),
    mul_pow,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem blend_step (A B M : E →L[ℝ] E)
    (x : ‖vec (M*A-1)‖^2 ≤ a) (y : ‖vec (M*B-1)‖^2 ≤ a) :
    ‖vec (M*blend A B-1)‖^2 ≤ a := by
  have e : M*blend A B-1 = blend (M*A-1) (M*B-1) := by
    rw [blend,blend,mul_smul_comm,mul_add]
    module
  rw [e]
  linarith only [blend_energy (M*A-1) (M*B-1),x,y,sq_nonneg ‖vec ((M*A-1)-(M*B-1))‖]

theorem blend_save [Nontrivial E] (V : Rot E) (A : E →L[ℝ] E)
    (pos : 0 ≤ δ) (notFixed : δ < ‖vec (op V*A-A)‖) :
    ‖vec (blend (op V*A) A)‖^2 + δ^2/4 ≤ ‖vec A‖^2 := by
  have h : ‖vec (op V*A)‖^2 = ‖vec A‖^2 := by rw [vec_scale,vec_scale,frame_left]
  linarith only [h,blend_energy (op V*A) A,pow_le_pow_left₀ pos notFixed.le 2]

theorem norm_lt_vec (A : E →L[ℝ] E) : ‖A‖ ≤ ‖vec A‖ := by
  have g := mat.le_opNorm (vec A)
  rw [mat_vec] at g
  exact g.trans (mul_le_of_le_one_left (norm_nonneg _) mat_bound)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Either a common nearly fixed map exists, or a midpoint walk would have negative squared norm. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)]

theorem core_average (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (short : ∀ k ≤ m, ∀ V ∈ C^k, ‖vec (op V-1)‖^2 ≤ a) :
    ∃ A : E →L[ℝ] E, ‖vec (A-1)‖^2 ≤ a ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, ‖vec (op V*A-1)‖^2 ≤ a := by
    induction k with
    | zero =>
      refine ⟨1, by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A g
      rw [sub_mul,one_mul] at d
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      refine blend_step _ _ _ ?_ (q j (by omega) W w)
      rw [← mul_assoc,← map_mul]
      exact q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v)
  obtain ⟨A,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The same singular cutoff controls both sides of all pair differences. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


theorem core_cut (h : ‖vec (A-1)‖^2 ≤ 10*r) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ 160*r ∧ ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 := by
  apply small_singular (by norm_num)
  rw [← vec_square]
  push_cast
  exact h.trans_eq (by ring)

theorem core_right (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ) :
    ‖(op V-op U)*Pᗮ.starProjection‖ ≤ 2*δ+‖op V-op U‖/4 := by
  let X := op V-op U
  have eq : X*A = (op V-1)*A-(op U-1)*A := by
    rw [← sub_mul,sub_sub_sub_cancel_right]
  have s : ‖X*A‖ ≤ 2*δ := by
    rw [eq,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add v u)
  have w : X*Pᗮ.starProjection = (X*A)*Pᗮ.starProjection-X*((A-1)*Pᗮ.starProjection) := by
    rw [← mul_assoc X (A-1),mul_sub,mul_one,sub_mul (X*A) X]
    abel
  change ‖X*Pᗮ.starProjection‖ ≤ _
  rw [w]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    Pᗮ.starProjection_norm_le).trans s)) ?_
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left p (norm_nonneg _)).trans_eq
    (by rw [← div_eq_mul_one_div]))

theorem core_compression (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ)
    (v' : ‖(op V⁻¹-1)*A‖ ≤ δ) (u' : ‖(op U⁻¹-1)*A‖ ≤ δ)
    (rec : ‖compression P V-compression P U‖ ≤ δ) :
    ‖op V-op U‖ ≤ 10*δ := by
  let X := op V-op U
  have a := core_right p v u
  have b := core_right p v' u'
  rw [← adj_op_inv,← adj_op_inv,← map_sub,adjoint.norm_map,
    ← proj_adj Pᗮ,← transpose_mul,adjoint.norm_map] at b
  have eq : X = P.starProjection*X*P.starProjection +
      Pᗮ.starProjection*X*P.starProjection+X*Pᗮ.starProjection := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul,sub_mul,mul_sub X 1 _,mul_one]
    abel
  have g := (norm_mul_le (Pᗮ.starProjection*X) P.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans b)
  have h : ‖X‖ ≤ (δ+(2*δ+‖op V-op U‖/4))+(2*δ+‖op V-op U‖/4) := by
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (compression_projected rec) g)) a)
  unfold X at h
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! All products have small Hilbert–Schmidt displacement. Midpoint descent then gives one common subspace. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)]

structure CoreBudget (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ε η δ : ℝ) (H m r : ℕ) : Prop where
  powers : 0 < H
  steps : 0 < m
  nn : 0 ≤ ε
  tiny : ε ≤ 1/100
  few : 3000*(dR E*ε^2) ≤ r
  scale : 0 ≤ η
  room : 8/H ≤ η^2
  dim : 4*r < finrank ℝ E
  walk : (finrank ℝ E:ℝ) * (5*m*η)^2 ≤ r
  tol : 0 ≤ δ
  many : 4*(finrank ℝ E:ℝ) < m*δ^2

theorem CoreAccess.common (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η δ H m r)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η)) :
    ∃ (A : E →L[ℝ] E) (P : Submodule ℝ E), finrank ℝ P ≤ 160*r ∧
      ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  have short (k : ℕ) (hk : k ≤ m) (V : Rot E) (hv : V ∈ C^k) :
      ‖vec (op V-1)‖^2 ≤ 10*r := by
    have nw := (p.words s b z.powers z.nn z.tiny z.few z.scale z.room z.dim base hk hv).2
    have pn := z.scale
    apply (nw.energy (by positivity)).trans
    have w : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
      refine le_trans ?_ z.walk
      gcongr
    linarith only [w]
  obtain ⟨A,c,f⟩ := core_average z.tol z.many short
  obtain ⟨P,o,w⟩ := core_cut c
  exact ⟨A,P,o,w,f⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Record the compression on a common subspace. Both sides of every difference can be estimated since the centered letters include all relative elements. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] [Finite I]

theorem CoreGuard.charge (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η ((2:ℝ)^q)⁻¹ H m r)
    (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (base : ∀ i ∈ S, ∀ j ∈ S, 1/100 < bias J ((R i)⁻¹*R j) ∧ NearOn ((R i)⁻¹*R j) 1 (r+r) (3*η)) :
    price S R δ ≤ 2^((q+3)*((160*r)*(160*r))) := by
  rcases eq_empty_or_nonempty S with e|⟨j,hj⟩
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨C,inside,all⟩ := p
  have sub : relatives S R ⊆ C := by
    intro X x
    obtain ⟨⟨i,h⟩,u,rfl⟩ := mem_image.mp x
    exact inside i (mem_product.mp u).1 h (mem_product.mp u).2
  have a : ∀ V ∈ relatives S R, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    intro X x
    obtain ⟨⟨i,h⟩,u,rfl⟩ := mem_image.mp x
    exact base i (mem_product.mp u).1 h (mem_product.mp u).2
  obtain ⟨A,P,g,w,f⟩ := (all.subset sub).common s b z a
  let Z := fun i => (R j)⁻¹*R i
  have y (i : I) (hi : i ∈ S) : Z i ∈ relatives S R :=
    mem_image.mpr ⟨(j,i),mem_product.mpr ⟨hj,hi⟩,rfl⟩
  have y' (i : I) (hi : i ∈ S) : (Z i)⁻¹ ∈ relatives S R := by
    simp only [Z,mul_inv_rev,inv_inv]
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  obtain ⟨u,num,col⟩ := realization S (fun i => compression P (Z i)) ((2:ℝ)^q)⁻¹
  refine cells.bound ⟨u,num.trans ((compression_cost P S Z q).trans ?_),?_⟩
  · gcongr
  intro i hi k hk ne eq
  have g := (core_compression w (f _ (y i hi)) (f _ (y k hk))
    (f _ (y' i hi)) (f _ (y' k hk)) (col i hi k hk ne eq)).trans le
  unfold Z at g
  rwa [map_mul op,map_mul op,← mul_sub,op_left] at g

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A trace cluster is covered with a single phase record and a square-dimensional record. -/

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
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] [Finite I]

omit [FiniteDimensional ℝ E] [Nontrivial E] [Finite I] in
theorem CoreGuard.subset {T : Finset I} (p : CoreGuard D J H m S R) (g : T ⊆ S) :
    CoreGuard D J H m T R := by
  obtain ⟨C,h,b⟩ := p
  exact ⟨C,fun _ x _ y => h _ (g x) _ (g y),b⟩

theorem CoreGuard.phase (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε ((2:ℝ)^l)⁻¹ ((2:ℝ)^q)⁻¹ H m r) (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (high : ∀ i ∈ S, EarlyOrbit D J H 1 (V⁻¹*R i) ∧ 1/100 < bias J (V⁻¹*R i)) :
    price S R δ ≤ 2^((l+3)*2+(q+3)*((160*r)*(160*r))) := by
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let Y := fun i => V⁻¹*R i
  have ex (i : I) : ∃ u : ℂ, i ∈ S → ‖u‖ = 1 ∧
      NearOn (Y i) (scaleMatrix J u) r ((2:ℝ)^l)⁻¹ := by
    by_cases h : i ∈ S
    · obtain ⟨u,w⟩ := NearOn.arc s (high i h).1 b z.powers z.nn z.tiny z.few z.scale z.room
        (high i h).2
      exact ⟨u,fun _ => w⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose u y using ex
  have fee := unit_family_cost S u (fun i hi => (y i hi).1.le) l
  rw [Complex.finrank_real_complex] at fee
  obtain ⟨T,h,_,c,f⟩ := select_data ne z.scale fee (fun i => op (R i)) δ
  rw [pow_add]
  refine c.trans (Nat.mul_le_mul_left _ ((p.subset h).charge s b z le ?_))
  have low (i) (hi : i ∈ T) : 1-bias J (Y i) ≤ ε^2 :=
    b.upper _ ((high i (h hi)).1.mem (by decide) z.powers) (high i (h hi)).2
  intro i hi j hj
  rw [show (R i)⁻¹ * R j = (Y i)⁻¹ * Y j by unfold Y; group]
  refine ⟨bias_step s z.nn z.tiny (by rw [bias_reverse s]; exact low i hi) (low j hj),?_⟩
  exact (y i (h hi)).2.translate (y j (h hj)).2 s (f i hi j hj)

theorem CoreGuard.cluster (p : CoreGuard D J H m S R) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε ((2:ℝ)^l)⁻¹ ((2:ℝ)^q)⁻¹ H m r) (le : 10*((2:ℝ)^q)⁻¹ ≤ δ)
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ n) :
    price S R δ ≤ n * 2^((l+3)*2+(q+3)*((160*r)*(160*r))) := by
  obtain ⟨C,inside,access⟩ := p
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let score := fun i j => bias J ((R i)⁻¹*R j)
  have sym (i j) : score i j = score j i := by
    rw [show score i j = bias J ((R i)⁻¹*R j) from rfl,← bias_reverse s,
      mul_inv_rev,inv_inv]
  have self (i) (_ : i ∈ S) : 1/50 ≤ score i i := by
    simp only [score,inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  have bound (T : Finset I) (t : T ⊆ S)
      (g : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → score i j < 1/50) : T.card ≤ n :=
    cap T t fun i hi j hj e =>
      b.small ((access.one z.steps (inside i (t hi) j (t hj))).mem (by decide) z.powers) z.nn z.tiny (g i hi j hj e)
  obtain ⟨T,h,j,hj,c,u⟩ := score_cluster S ne (fun i => op (R i)) δ score (1/50)
    sym self bound
  have p : CoreGuard D J H m S R := ⟨C,inside,access⟩
  refine c.trans (Nat.mul_le_mul_left _ ((p.subset h).phase (V := R j) s b z le ?_))
  intro i hi
  exact ⟨access.one z.steps (inside j hj i (h hi)),
    (by norm_num : (1:ℝ)/100 < 1/50).trans_le (u i hi)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
