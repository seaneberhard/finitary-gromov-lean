/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeFourth

/-! A small mean square in the output can be discarded uniformly in the input probe, at the cost of a square root. The probe is allowed to depend on the field. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 2800000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 600001 ≤ t}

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

theorem product_switch {w a b : ℝ} (p : 0 < w) (e : 0 ≤ a) (u : a ≤ 1) (n : 0 ≤ b) :
    a*b ≤ w*a+w⁻¹*b^2 := by
  rcases le_total b w with h|h
  · rw [mul_comm a]
    exact (mul_le_mul_of_nonneg_right h e).trans (le_add_of_nonneg_right (by positivity))
  · refine (mul_le_of_le_one_left n u).trans (le_add_of_nonneg_of_le (mul_nonneg p.le e) ?_)
    rw [le_inv_mul_iff₀ p,sq]
    exact mul_le_mul_of_nonneg_right h n

theorem probe_switch (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (X : F →L[ℝ] F) (p : 0 < r) :
    probeSq f X ≤ r*meanSq f+r⁻¹*(3*‖vec X‖^4) := by
  have a := (meanSq_int c b).const_mul r
  have v := (map_four_int X).const_mul r⁻¹
  refine (integral_mono (probe_int c b X) (int_add a v) fun g => ?_).trans ?_
  · have l := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (f g) (X g)) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at l
    have w := product_switch p (sq_nonneg ‖f g‖) (pow_le_one₀ (norm_nonneg _) (b g))
      (sq_nonneg ‖X g‖)
    rw [← pow_mul] at w
    exact l.trans w
  · rw [integral_add a v,integral_const_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (map_four X) (inv_pos.mpr p).le)

theorem probe_error (big : 600001 ≤ t) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (e : meanSq f ≤ invPower t 2340) (m : ‖vec X‖ ≤ 8) :
    probeSq f X ≤ invPower t 1169 := by
  have a := power_pos big 1170
  have l := (mul_le_mul_of_nonneg_left e a.le).trans
    (power_inv_bound big (by decide : 1170+1170 ≤ 2340))
  have d : 3*‖vec X‖^4 ≤ 12288 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m 4)
      (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)
  refine (probe_switch c b X a).trans ?_
  have g := invPower_gain big (by decide : 1169 < 1170) (by norm_num : (12289:ℝ) ≤ 600001)
  linarith only [l,mul_le_mul_of_nonneg_left d (inv_pos.mpr a).le,g]

theorem probe_complement (Q : Submodule ℝ F) (c : Continuous f)
    (b : ∀ g, ‖f g‖ ≤ 1) (X : F →L[ℝ] F) :
    probeSq (projected Qᗮ f) X ≤ 2*(probeSq f X+probeSq (projected Q f) X) := by
  have a := probe_int c b X
  have y := probe_int (projected_cont Q c) (projected_le Q b) X
  refine (integral_mono (probe_int (projected_cont Qᗮ c) (projected_le Qᗮ b) X)
    ((int_add a y).const_mul 2) fun g => ?_).trans ?_
  · simp only [projected,starProjection_orthogonal_val,inner_sub_left]
    linarith only [sq_nonneg (⟪f g,X g⟫+⟪Q.starProjection (f g),X g⟫)]
  · rw [integral_const_mul,integral_add a y]
    exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations
