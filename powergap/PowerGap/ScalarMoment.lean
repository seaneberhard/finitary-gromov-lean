/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OneInput

/-! On the complement of the median exception every directional second moment is within twice the spectral tolerance of the average there. -/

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
theorem moment_project (Q : Submodule ℝ F) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    ⟪moment (projected Q f),dyad z⟫ = ⟪moment f,dyad (Q.starProjection z)⟫ := by
  rw [moment_eq (projected_cont Q c) (projected_le Q b),moment_eq c b]
  simp only [projected,inner_starProjection_left_eq_right]

def ScalarOn (Q : Submodule ℝ F) (f : F → F) (θ ε : ℝ) : Prop :=
  ∀ z : F, |⟪moment f,dyad z⟫-θ*‖Q.starProjection z‖^2| ≤ ε*‖Q.starProjection z‖^2

omit [DecidableEq (Rot F)] in
theorem MedianCut.is_scalar (a : MedianCut big k P f T)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    ∃ θ, ScalarOn Tᗮ (projected Tᗮ f) θ (tower t 4)⁻¹ := by
  obtain ⟨θ,h⟩ := a.scalar
  refine ⟨θ,fun z => ?_⟩
  rw [moment_project _ c b]
  let v := Tᗮ.starProjection z
  let D := Tᗮ.starProjection*(mat (moment f)-θ • 1)
  have a : |⟪D v,v⟫| ≤ (tower t 4)⁻¹*‖v‖^2 :=
    (norm_inner_le_norm (𝕜 := ℝ) (D v) v).trans ((mul_le_mul_of_nonneg_right
      (D.le_opNorm v) (norm_nonneg _)).trans (by
        rw [mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)))
  change |⟪Tᗮ.starProjection (mat (moment f) v-θ • v),v⟫| ≤ _ at a
  rw [inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (show v ∈ Tᗮ from Tᗮ.starProjection_apply_mem z),
    inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mat_inner] at a
  exact a

omit [DecidableEq (Rot F)] in
theorem projected_trace (Q : Submodule ℝ F) (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    let e := stdOrthonormalBasis ℝ Q
    (∑ i, ⟪moment (projected Q f),dyad (e i : F)⟫) = meanSq (projected Q f) := by
  intro e
  have v (i) : Integrable (fun g => ⟪projected Q f g,(e i : F)⟫^2) (stdGaussian F) := by
    have u : ‖(e i : F)‖ ≤ 1 := (e.orthonormal.norm_eq_one i).le
    refine unit_integrable (c := 1) (((projected_cont Q c).inner
      continuous_const).pow 2).aestronglyMeasurable fun g => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((inner_estimate _ u).trans (projected_le Q b g))
  simp_rw [moment_eq (projected_cont Q c) (projected_le Q b)]
  rw [← integral_finsetSum univ (fun i _ => v i)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  exact (sum_congr rfl fun i _ => by rw [real_inner_comm]; rfl).trans
    (parseval_real e (Q.orthogonalProjectionOnto (f g)))

omit [DecidableEq (Rot F)] in
theorem ScalarOn.trace (h : ScalarOn Q (projected Q f) θ ε)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    |meanSq (projected Q f)-(finrank ℝ Q:ℝ)*θ| ≤ (finrank ℝ Q:ℝ)*ε := by
  let e := stdOrthonormalBasis ℝ Q
  have v (i) : |⟪moment (projected Q f),dyad (e i : F)⟫-θ| ≤ ε := by
    have w := h (e i)
    rwa [starProjection_eq_self_iff.mpr (e i).prop,norm_coe,e.orthonormal.norm_eq_one,
      one_pow,mul_one,mul_one] at w
  have u := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun i _ => v i)
  rw [sum_sub_distrib,show (∑ i, ⟪moment (projected Q f),dyad (e i : F)⟫) =
    meanSq (projected Q f) from projected_trace Q c b] at u
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using u

omit [BorelSpace F] [DecidableEq (Rot F)] in
theorem meanSq_le (b : ∀ g, ‖f g‖ ≤ 1) : meanSq f ≤ 1 := by
  have c : ‖(meanSq f : ℝ)‖ ≤ 1 :=
    integral_uniform fun g => (Real.norm_of_nonneg (sq_nonneg _)).le.trans
      (pow_le_one₀ (norm_nonneg _) (b g))
  exact (le_abs_self _).trans c

end Sketch
end BGT.Gap.Power.Rotations
