/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarMoment

/-! The covariance bounds retain the lower bound in terms of the actual mean square. The upper bound and the Hilbert–Schmidt estimate hold unconditionally. -/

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

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

omit [DecidableEq (Rot F)] in
theorem ScalarOn.center (h : ScalarOn Q (projected Q f) θ ε) (c : Continuous f)
    (b : ∀ g, ‖f g‖ ≤ 1) (r : 0 < dR Q) (z : F) :
    |⟪moment (projected Q f),dyad z⟫ - (meanSq (projected Q f)/dR Q)*‖Q.starProjection z‖^2|
      ≤ 2*ε*‖Q.starProjection z‖^2 := by
  have e := h.trace c b
  have m : |meanSq (projected Q f)/dR Q-θ| ≤ ε := by
    rw [show meanSq (projected Q f)/dR Q-θ = (meanSq (projected Q f)-dR Q*θ)/dR Q by field_simp,abs_div,abs_of_pos r,div_le_iff₀ r,mul_comm ε]
    exact e
  have u := mul_le_mul_of_nonneg_right m (sq_nonneg ‖Q.starProjection z‖)
  rw [← abs_of_nonneg (sq_nonneg ‖Q.starProjection z‖),← abs_mul,sub_mul] at u
  rw [abs_of_nonneg (sq_nonneg ‖Q.starProjection z‖)] at u
  exact (abs_sub_le _ (θ*‖Q.starProjection z‖^2) _).trans (by
    rw [abs_sub_comm (θ*_)]
    linarith only [u,h z])

omit [DecidableEq (Rot F)] in
theorem ScalarOn.bounds [Nontrivial F] (h : ScalarOn Q (projected Q f) θ ε)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (l : dR F ≤ 2*dR Q) (small : ε ≤ 1/dR F) (z : F) :
    ⟪moment (projected Q f),dyad z⟫ ≤ 4/dR F*‖z‖^2 ∧
    (meanSq (projected Q f)/dR F-2*ε)*‖Q.starProjection z‖^2 ≤
      ⟪moment (projected Q f),dyad z⟫ := by
  have p : 0 < dR F := dR_pos
  have r : 0 < dR Q := by linarith only [p,l]
  have e := abs_le.mp (h.center c b r z)
  have y : meanSq (projected Q f)/dR Q ≤ 2/dR F := by
    rw [div_le_div_iff₀ r p]
    exact (mul_le_of_le_one_left p.le (meanSq_le (projected_le Q b))).trans l
  have x : meanSq (projected Q f)/dR F ≤ meanSq (projected Q f)/dR Q :=
    div_le_div_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _) r
      (Nat.cast_le.mpr (Submodule.finrank_le _))
  have d := sq_nonneg ‖Q.starProjection z‖
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le z) _) (by positivity))
    have m : meanSq (projected Q f)/dR Q+2*ε ≤ 4/dR F := by
      rw [show 4/dR F = 2/dR F + 2*(1/dR F) by ring]
      exact add_le_add y (by gcongr)
    linarith only [e.2,mul_le_mul_of_nonneg_right m d]
  · linarith only [e.1,mul_le_mul_of_nonneg_right x d]

omit [DecidableEq (Rot F)] in
theorem moment_hs (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (p : 0 ≤ a)
    (h : ∀ z, ⟪moment f,dyad z⟫ ≤ a*‖z‖^2) : ‖moment f‖^2 ≤ a := by
  rw [← real_inner_self_eq_norm_sq]
  have v : ⟪moment f,moment f⟫ = ∫ g, ⟪dyad (f g),moment f⟫ ∂stdGaussian F :=
    inner_avg (dyad_int c b) _
  rw [v]
  refine (integral_mono ((dyad_int c b).inner_const (moment f)) (integrable_const a)
    (fun g => ?_)).trans_eq (by simp)
  change ⟪dyad (f g),moment f⟫ ≤ a
  refine (real_inner_comm (moment f) (dyad (f g))).le.trans ?_
  exact (h (f g)).trans (mul_le_of_le_one_right p (pow_le_one₀ (norm_nonneg _) (b g)))

end Sketch
end BGT.Gap.Power.Rotations
