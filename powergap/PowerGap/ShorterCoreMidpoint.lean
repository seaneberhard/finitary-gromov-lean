/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterPartOrbit
public import PowerGap.ShorterRawFit
public import PowerGap.ShorterScoreCost

/-! A dimension-free comparison of the values of a convex function at two independent Gaussian points. Use as many steps of a quarter turn as the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

def pathScore (f : F → F) (v : ℝ) (n : ℕ) (z : F × F) :=
  (∑ i ∈ range n, stepScore f v i z)*(n:ℝ)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem path_bound (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) {n : ℕ} (finish : (n:ℝ)*v = Real.pi/2) (z : F × F) :
    (p z.1-p z.2)^2 ≤ pathScore f v n z := by
  let y (i : ℕ) := p (spinPair (i*v) z).1
  have e : p z.1-p z.2 = ∑ i ∈ range n, (y i-y (i+1)) := by
    rw [sum_range_sub']
    simp only [y,Nat.cast_zero,zero_mul,spin_zero,finish,spin_end]
  rw [e,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _).trans
    ((sum_abs_square (fun i => y i-y (i+1)) n).trans ?_)
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  unfold y
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact spinScore_both b h (i*v) v z

theorem path_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (n : ℕ) :
    Integrable (pathScore f v n) (twins F) :=
  (integrable_finsetSum _ (fun i _ => step_int c b v i)).mul_const _

theorem path_cost (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (n : ℕ) :
    (∫ z, pathScore f v n z ∂twins F) ≤
      (n:ℝ)*(4*v^4*dR F+4*v^2)*n := by
  unfold pathScore
  rw [integral_mul_const,integral_finsetSum _ (fun i _ => step_int c b v i)]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum (s := range n) (fun i _ => step_avg c b v i)).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul])) (by positivity)

theorem path_finish (p : 1 ≤ a) (e : a*v = Real.pi/2) :
    a*(4*v^4*a+4*v^2)*a ≤ 80 := by
  have z : 0 ≤ a := zero_le_one.trans p
  have u : v^2*a ≤ 4 := by
    have l := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi/2)
      (by linarith only [Real.pi_le_four] : Real.pi/2 ≤ 2) 2
    rw [← e,mul_pow] at l
    linarith only [l,mul_le_mul_of_nonneg_right (show a ≤ a^2 by nlinarith only [p]) (sq_nonneg v)]
  have t : (a*v)^2 ≤ 4 := by
    rw [e]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi/2)
      (by linarith only [Real.pi_le_four] : Real.pi/2 ≤ 2) _).trans (by norm_num)
  linarith only [mul_le_mul t u (mul_nonneg (sq_nonneg _) z) (by norm_num),t]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Compare two coupled Gaussian inputs by inserting one independent vector. No smoothness beyond a continuous bounded choice of supporting vector is required. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

theorem rotate_first (U : Rot F) :
    MeasurePreserving (fun z => (U z.1,z.2)) (twins F) (twins F) := by
  refine ⟨by fun_prop,?_⟩
  have e := Measure.map_prod_map (stdGaussian F) (stdGaussian F)
    U.continuous.measurable measurable_id
  rw [stdGaussian_map,Measure.map_id] at e
  exact e.symm

theorem path_average [Nontrivial F] (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ z, pathScore f ((Real.pi/2)/dR F) (finrank ℝ F) z ∂twins F) ≤ 80 :=
  (path_cost c b _ _).trans (path_finish dR_one (mul_div_cancel₀ _ dR_pos.ne'))

omit [MeasurableSpace F] [BorelSpace F] in
theorem path_majorant [Nontrivial F] (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (U : Rot F) (z : F × F) :
    (p (U z.1)-p z.1)^2 ≤
      2*(pathScore f ((Real.pi/2)/dR F) (finrank ℝ F) (U z.1,z.2) +
        pathScore f ((Real.pi/2)/dR F) (finrank ℝ F) z) := by
  have e : (finrank ℝ F : ℝ)*((Real.pi/2)/dR F) = Real.pi/2 :=
    mul_div_cancel₀ _ dR_pos.ne'
  linarith only [path_bound b h e z,path_bound b h e (U z.1,z.2),
    sq_nonneg (p (U z.1)+p z.1-2*p z.2)]

theorem rotation_variance [Nontrivial F] (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (d : Continuous p) (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (U : Rot F) :
    Integrable (fun g => (p (U g)-p g)^2) (stdGaussian F) ∧
    (∫ g, (p (U g)-p g)^2 ∂stdGaussian F) ≤ 320 := by
  let Y (g : F) := (p (U g)-p g)^2
  have v : Continuous Y := by unfold Y; fun_prop
  have a := path_int c b ((Real.pi/2)/dR F) (finrank ℝ F)
  have m := pull_int (rotate_first U) a
  have j := (int_add m a).const_mul 2
  have y : Integrable (fun z => Y z.1) (twins F) := by
    refine j.mono' (v.comp continuous_fst).aestronglyMeasurable (.of_forall fun z => ?_)
    change ‖(p (U z.1)-p z.1)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact path_majorant b h U z
  constructor
  · have t := (integrable_map_measure (μ := twins F) (f := Prod.fst)
      v.aestronglyMeasurable measurable_fst.aemeasurable).mpr y
    rwa [twins_fst.map_eq] at t
  · change (∫ g, Y g ∂stdGaussian F) ≤ _
    rw [← pull_cont twins_fst v]
    refine (integral_mono y j (path_majorant b h U)).trans ?_
    rw [integral_const_mul,integral_add m a,pull_avg (rotate_first U) a]
    linarith only [path_average c b]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A skew increment is quadratically close to an exact rotation, by the finite-dimensional polar lemma. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {D X : F →L[ℝ] F} {w r ε : ℝ} {g : F}

theorem skew_inner_zero (sk : adjoint X = -X) (g : F) : ⟪g,X g⟫ = 0 := by
  have h := X.adjoint_inner_left g g
  rw [sk,neg_apply,inner_neg_left,real_inner_comm g] at h
  linarith only [h]

theorem skew_shift (sk : adjoint X = -X) (b : ‖X‖^2 ≤ ε) (g : F) :
    ‖g‖ ≤ ‖(1+X) g‖ ∧ ‖(1+X) g‖ ≤ (1+ε)*‖g‖ := by
  have p := (sq_nonneg _).trans b
  have y : ‖(1+X) g‖^2 = ‖g‖^2+‖X g‖^2 := by
    change ‖g+X g‖^2 = _
    rw [norm_add_sq_real,skew_inner_zero sk]
    ring
  constructor
  · exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans y.ge) (norm_nonneg _)
  · have l := pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm g) 2
    rw [mul_pow] at l
    apply le_of_sq_le_sq _ (by positivity)
    rw [y,mul_pow]
    have e : 1+‖X‖^2 ≤ (1+ε)^2 := by linarith only [p,b,sq_nonneg ε]
    linarith only [l,mul_le_mul_of_nonneg_right e (sq_nonneg ‖g‖)]

theorem skew_motion (sk : adjoint X = -X) (b : ‖X‖^2 ≤ ε) (q : ε < 1) :
    ∃ U : Rot F, ∀ g, ‖U g-(g+X g)‖ ≤ 3*ε*‖g‖ := by
  let T := (1-ε) • (1+X)
  have e : 0 ≤ ε := (sq_nonneg _).trans b
  have p := sub_pos.mpr q
  have ha (g : F) : ‖T g‖ = (1-ε)*‖(1+X) g‖ := by
    unfold T
    rw [smul_apply,norm_smul,Real.norm_of_nonneg p.le]
  have r : ‖T‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro g
    rw [ha]
    refine (mul_le_mul_of_nonneg_left (skew_shift sk b g).2 p.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg ε]) (norm_nonneg _)
  obtain ⟨U,h⟩ := polar T e q r fun g => (mul_le_mul_of_nonneg_left
    (skew_shift sk b g).1 p.le).trans_eq (ha g).symm
  refine ⟨U,fun g => ?_⟩
  have a : ‖U g-T g‖ ≤ ε*‖g‖ :=
    ((op U-T).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have c : ‖T g-(g+X g)‖ ≤ 2*ε*‖g‖ := by
    change ‖(1-ε) • ((1+X) g)-(1+X) g‖ ≤ _
    rw [sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg e]
    refine (mul_le_mul_of_nonneg_left (skew_shift sk b g).2 e).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [q,e]) (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T g) _).trans (by linarith only [a,c])

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A quadratic bound for projections of a supporting vector onto a skew rotation of its input. Apply a polar correction in both signs and use the quarter-turn estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {D X : F →L[ℝ] F} {w r ε : ℝ} {g : F}

open ProbabilityTheory MeasureTheory
variable {f : F → F} {p : F → ℝ} {U V : Rot F}

omit [FiniteDimensional ℝ F] in
theorem skew_compare (b : ∀ g, ‖f g‖ ≤ 1) (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g)
    (fix : ∀ g, ‖U g-(g+X g)‖ ≤ 3*ε*‖g‖) (g : F) :
    ⟪f g,X g⟫ ≤ p (U g)-p g+3*ε*‖g‖ := by
  have e := (le_abs_self _).trans (inner_estimate (g+X g-U g) (b g))
  rw [norm_sub_rev,real_inner_comm,inner_sub_right,inner_add_right] at e
  have y := h g (U g)
  rw [inner_sub_right] at y
  linarith only [e,y,fix g]

theorem square_from_sides {a b c d : ℝ} (h : a ≤ b+d) (k : -a ≤ c+d) :
    a^2 ≤ 2*(b^2+c^2+d^2) := by
  rcases le_total 0 a with r|r
  · linarith only [pow_le_pow_left₀ r h 2,sq_nonneg (b-d),sq_nonneg c]
  · linarith only [pow_le_pow_left₀ (neg_nonneg.mpr r) k 2,sq_nonneg (c-d),sq_nonneg b]

variable [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem skew_estimate (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (d : Continuous p) (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g)
    (sk : adjoint X = -X) (sm : ‖X‖^2 ≤ ε) (q : ε < 1) :
    (∫ g, ⟪f g,X g⟫^2 ∂stdGaussian F) ≤ 1280+18*ε^2*dR F := by
  obtain ⟨U,m⟩ := skew_motion sk sm q
  obtain ⟨V,n⟩ := skew_motion (X := -X) (by rw [map_neg,sk]) (by rwa [norm_neg]) q
  have a := rotation_variance c b d h U
  have e := rotation_variance c b d h V
  have i := (gaussPow (F := F) 2).const_mul ((3*ε)^2)
  have j := int_add a.1 e.1
  have l := (int_add j i).const_mul 2
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    l (.of_forall fun g => ?_)).trans ?_
  · have w := skew_compare b h n g
    rw [neg_apply,inner_neg_right] at w
    simpa only [mul_pow] using square_from_sides (skew_compare b h m g) w
  · rw [integral_const_mul,integral_add j i,integral_add a.1 e.1,integral_const_mul,
      gaussNormSq]
    linarith only [a.2,e.2]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The fourth moment of the Gaussian radius and the exact variance of its square. These control both radial clipping errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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

theorem wick_two (x y : F) : (∫ g, ⟪x,g⟫^2*⟪y,g⟫^2 ∂stdGaussian F) =
    ‖x‖^2*‖y‖^2+2*⟪x,y⟫^2 := by
  simp_rw [sq]
  refine (wick4 x x y y).trans ?_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

theorem wick_two_int (x y : F) : Integrable (fun g => ⟪x,g⟫^2*⟪y,g⟫^2) (stdGaussian F) := by
  simp_rw [sq]
  exact fourCoord_int _ _ _ _

theorem gauss_axis_radial (x : F) :
    (∫ g, ⟪x,g⟫^2*‖g‖^2 ∂stdGaussian F) = ‖x‖^2*(dR F+2) := by
  let e := stdOrthonormalBasis ℝ F
  simp_rw [← parseval_real e,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => wick_two_int _ (e i))]
  simp only [wick_two,e.orthonormal.norm_eq_one,one_pow,mul_one,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,e.sum_sq_inner_right]
  simp_rw [real_inner_comm _ x,parseval_real,dR]
  ring

theorem gauss_axis_radial_int (x : F) :
    Integrable (fun g => ⟪x,g⟫^2*‖g‖^2) (stdGaussian F) := by
  let e := stdOrthonormalBasis ℝ F
  simp_rw [← parseval_real e,Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => wick_two_int _ _

theorem gauss_radius_four :
    (∫ g : F, ‖g‖^4 ∂stdGaussian F) = dR F*(dR F+2) := by
  let e := stdOrthonormalBasis ℝ F
  have w (g : F) : ‖g‖^4 = ∑ i, ⟪e i,g⟫^2*‖g‖^2 := by
    rw [← Finset.sum_mul,parseval_real]
    ring
  simp_rw [w]
  rw [integral_finsetSum _ (fun i _ => gauss_axis_radial_int _)]
  simp [gauss_axis_radial,e.orthonormal.norm_eq_one,dR]
  ring

theorem gauss_radius_var :
    (∫ g : F, (‖g‖^2-dR F)^2 ∂stdGaussian F) = 2*dR F := by
  have y (g : F) : (‖g‖^2-dR F)^2 = ‖g‖^4-2*dR F*‖g‖^2+dR F^2 := by ring
  have a := gaussPow (F := F) 4
  have b := (gaussPow (F := F) 2).const_mul (2*dR F)
  simp_rw [y]
  rw [integral_add (int_sub a b) (integrable_const _),integral_sub a b,integral_const_mul,
    gauss_radius_four,gaussNormSq,integral_const,probReal_univ,one_smul]
  ring

theorem gauss_radius_var_int : Integrable (fun g : F => (‖g‖^2-dR F)^2) (stdGaussian F) := by
  have y (g : F) : (‖g‖^2-dR F)^2 = ‖g‖^4-2*dR F*‖g‖^2+dR F^2 := by ring
  simp_rw [y]
  exact int_add (int_sub (gaussPow _) ((gaussPow _).const_mul _)) (integrable_const _)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Room in the skew-probe estimates. The auxiliary scaling tests a skew matrix with operator norm at most t to the power minus 137000. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Linear probes of a Gaussian field. The transverse component is tested against the identity and a skew probe before discarding its exceptional directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Clipping the reward is inexpensive in the square of a linear probe. A bounded probe needs only the fourth moment of the Gaussian radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A skew probe cannot detect a large component of the uncut transverse field, even though the field may depend on its input. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! The fourth moment of a Gaussian vector under an arbitrary linear map is controlled by its Hilbert–Schmidt norm alone. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! The Hilbert–Schmidt cost on and off a small exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! A descent by midpoints, keeping the distance to the identity bounded after arbitrary continuations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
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
end BGT.Gap.Power.Rotations.Shorter
end
