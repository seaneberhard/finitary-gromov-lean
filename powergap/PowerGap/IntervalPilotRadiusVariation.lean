/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBiasedWord
public import PowerGap.IntervalPilotGaussianDeviation
public import PowerGap.PilotPrelude

/-! The average change of a Lipschitz function under independent Gaussian noise is quadratic in the amplitude. No derivative estimates enter. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The expected length deficit of the tilted mean, including the cost of clipping a large Gaussian reward. Only first and fourth Gaussian moments are used. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use the same energy ratio to set the covariance threshold and the target mean-square error. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The length part of the orbit loss is negligible. Every remaining witness has substantial energy in its retained transverse component. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Rotate two independent standard vectors through an angle. Position and velocity remain independent standard vectors at every time. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An upper bound on one squared increment of a convex function using its supporting vectors at the two endpoints. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For an independent pair the integral of the squared velocity component is at most one. This controls the cost of every step of a quarter turn. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A dimension-free comparison of the values of a convex function at two independent Gaussian points. Use as many steps of a quarter turn as the dimension. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Compare two coupled Gaussian inputs by inserting one independent vector. No smoothness beyond a continuous bounded choice of supporting vector is required. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A skew increment is quadratically close to an exact rotation, by the finite-dimensional polar lemma. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A quadratic bound for projections of a supporting vector onto a skew rotation of its input. Apply a polar correction in both signs and use the quarter-turn estimate. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The fourth moment of the Gaussian radius and the exact variance of its square. These control both radial clipping errors. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end
