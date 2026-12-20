/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedMotion

/-! A fourth-moment bound suffices to make the upper eigenspace cheap to record. This estimate uses the output covariance upper bound only. -/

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
variable {D X Y : F →L[ℝ] F}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem pair_truncate (p : 0 < r) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (g h : F) :
    ⟪dyad (x ⊗ₜ[ℝ] g),dyad (y ⊗ₜ[ℝ] h)⟫ ≤ r*⟪dyad x,dyad y⟫+r⁻¹*⟪h,g⟫^4 := by
  have l : |⟪x,y⟫| ≤ 1 := (norm_inner_le_norm (𝕜 := ℝ) x y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) b).trans a)
  have u : ⟪x,y⟫^2 ≤ 1 := (sq_abs _).symm.le.trans (pow_le_one₀ (abs_nonneg _) l)
  rw [dyad_inner,inner_tmul,mul_pow,dyad_inner,real_inner_comm g h,
    show (4:ℕ) = 2*2 by decide,pow_mul]
  exact product_switch p (sq_nonneg _) u (sq_nonneg _)

theorem mixed_at (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (p : 0 < r)
    (h : ∀ z, ⟪moment f,dyad z⟫ ≤ a*‖z‖^2) (w : 0 ≤ a) (g : F) :
    ⟪dyad (tandem f g),mixed f⟫ ≤ r*a+r⁻¹*(3*‖g‖^4) := by
  have s := ((dyad_int c b).inner_const (dyad (f g))).const_mul r
  have v := (gauss_four_int g).const_mul r⁻¹
  have u := (h (f g)).trans (mul_le_of_le_one_right w (pow_le_one₀ (norm_nonneg _) (b g)))
  rw [real_inner_comm (mixed f),mixed,inner_avg (mixed_int c b)]
  refine (integral_mono ((mixed_int c b).inner_const (dyad (tandem f g)))
    (int_add s v) fun z => pair_truncate p (b z) (b g) z g).trans ?_
  rw [integral_add s v,integral_const_mul,integral_const_mul,gauss_four_eq,
    ← inner_avg (dyad_int c b)]
  exact add_le_add (mul_le_mul_of_nonneg_left u p.le) le_rfl

theorem mixed_hs (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (p : 0 < r)
    (h : ∀ z, ⟪moment f,dyad z⟫ ≤ a*‖z‖^2) (w : 0 ≤ a) :
    ‖mixed f‖^2 ≤ r*a+r⁻¹*(3*(dR F*(dR F+2))) := by
  have s := integrable_const (μ := stdGaussian F) (r*a)
  have v := ((gaussPow (F := F) 4).const_mul 3).const_mul r⁻¹
  rw [← real_inner_self_eq_norm_sq]
  have eq : ⟪mixed f,mixed f⟫ = ∫ g, ⟪dyad (tandem f g),mixed f⟫ ∂stdGaussian F :=
    inner_avg (mixed_int c b) _
  rw [eq]
  refine (integral_mono ((mixed_int c b).inner_const (mixed f)) (int_add s v)
    (mixed_at c b p h w)).trans_eq ?_
  rw [integral_add s v,integral_const_mul,integral_const_mul,integral_const_mul,gauss_radius_four]
  simp

theorem mixed_budget (big : 6000001 ≤ t) {d : ℝ}
    (lo : power t 293598 ≤ d) (hi : d ≤ power t 300000) :
    power t 450000*(4/d)+(power t 450000)⁻¹*(3*(d*(d+2))) ≤ power t 156405 := by
  have dp := (power_pos big _).trans_le lo
  have u : power t 450000*(4/d) ≤ power t 156403 := by
    rw [← mul_div_assoc,div_le_iff₀ dp,mul_comm _ (4:ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (power_pos big _).le)
    rw [power_mul]
    exact power_gain big (by decide) (by norm_num)
  have v : (power t 450000)⁻¹*(3*(d*(d+2))) ≤ power t 156403 := by
    rw [inv_mul_le_iff₀ (power_pos big _),power_mul]
    have m : d+2 ≤ 3*power t 300000 := by linarith only [hi,power_one big 300000]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hi m (by positivity)
      (power_pos big _).le) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [mul_left_comm (power _ _),← mul_assoc,power_mul]
    exact power_gain big (by decide) (by norm_num)
  exact (add_le_add u v).trans ((two_mul _).symm.le.trans
    (power_gain big (by decide) (by norm_num)))

variable [DecidableEq (Rot F)] [Nontrivial F]
  {A : Type} [Finite A] {u : Finset A} {B : A → Rot F} {T : Submodule ℝ F}

theorem Selected.mixed_size (s : Selected big k u B ν x M T) :
    ‖mixed (kept ν t x M T)‖^2 ≤ power t 156405 :=
  (mixed_hs s.smooth.cont s.smooth.bound (power_pos big 450000) (fun z => (s.axis z).1)
    (div_nonneg (by norm_num) dR_pos.le)).trans
      (mixed_budget big (Nat.cast_le.mpr s.family.rank) (Nat.cast_le.mpr s.family.dim))

end Sketch
end BGT.Gap.Power.Rotations
