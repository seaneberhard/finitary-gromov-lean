/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FewLarge

/-! After projecting off the median exception the mean square loss fits the budget for every input apart from a small list. -/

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

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

def meanSq (f : F → F) : ℝ := ∫ g, ‖f g‖^2 ∂stdGaussian F

def projected (T : Submodule ℝ F) (f : F → F) (g : F) := T.starProjection (f g)

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem projected_cont (T : Submodule ℝ F) (c : Continuous f) : Continuous (projected T f) :=
  T.starProjection.continuous.comp c

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] in
theorem projected_le (T : Submodule ℝ F) (b : ∀ g, ‖f g‖ ≤ 1) (g : F) :
    ‖projected T f g‖ ≤ 1 := (T.norm_starProjection_apply_le _).trans (b g)

omit [DecidableEq (Rot F)] in
theorem meanSq_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => ‖f g‖^2) (stdGaussian F) :=
  unit_integrable (c.norm.pow 2).aestronglyMeasurable (c := 1)
    fun g => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (pow_le_one₀ (norm_nonneg _) (b g))

omit [DecidableEq (Rot F)] in
theorem MedianCut.removed (a : MedianCut big k P f T)
    (h : Captures P id (2*t^297100) (slack big k 110) (tower t 10)⁻¹ Q)
    (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (ok : meanSq (projected Q f) ≤ invPower t 2686) :
    meanSq (projected T f) ≤ invPower t 2684 := by
  have v := (meanSq_int (projected_cont Q c) (projected_le Q b)).const_mul 2
  have z := integrable_const (μ := stdGaussian F) (2*((tower t 10)⁻¹)^2)
  have stable : Fixed P id T.starProjection (slack big k 110) :=
    fun V p => (a.stable V p).trans (slack_mono _ _ (by decide))
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (v.add z)
    (.of_forall fun g => capture_sq h a.rank stable (inv_pos.mpr (tower_pos _ _)).le
      (b g))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add v z,integral_const_mul,integral_const,probReal_univ,one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left ok (by norm_num)) le_rfl).trans (few_removed big)

theorem WeakFamily.good_inputs [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (fix : correction e ν (temp t) M = M) :
    ∃ s : Finset I, (s.card:ℝ) ≤ (Fintype.card I:ℝ)*(testBias t/16) ∧
      ∀ i ∉ s, ∃ T, MedianCut big k (relatives u B) (transverse ν (temp t) (e i) M) T ∧
        meanSq (projected T (transverse ν (temp t) (e i) M)) ≤ invPower t 2684 := by
  obtain ⟨Q,r,h⟩ := a.common
  let m (i : I) := meanSq (projected Q (transverse ν (temp t) (e i) M))
  have p (i : I) : 0 ≤ m i := integral_nonneg (fun _ => sq_nonneg _)
  have u := (residual_subspace e (temp_pos big) (temp_dim a.dim) fix Q).trans
    (few_budget big r a.rank)
  obtain ⟨s,z,d⟩ := few_large (invPower_pos big _) p u
  refine ⟨s,z,fun i hi => ?_⟩
  have q := (e.orthonormal.norm_eq_one i).le
  obtain ⟨T,b⟩ := a.cut law q fix
  exact ⟨T,b,b.removed h (transverse_cont ν (temp_pos big) q M)
    (transverse_le ν _ q M) (d i hi)⟩

end Sketch
end BGT.Gap.Power.Rotations
