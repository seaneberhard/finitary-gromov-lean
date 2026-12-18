/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticCriterion

/-! The singleton flattening is small by applying the second-degree Bessel inequality to the vector field obtained by contracting one output slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x y : F} {H : F → E}

open TensorProduct ContinuousLinearMap

variable {f : F → F} {a b r : ℝ} {D : F ⊗[ℝ] F}

def contracted (f : F → F) (x g : F) := ⟪f g,x⟫ • f g

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem contracted_le (b : ∀ g, ‖f g‖ ≤ 1) (x g : F) :
    ‖contracted f x g‖ ≤ ‖⟪f g,x⟫‖ := by
  rw [contracted,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (b g)

theorem contracted_pair (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (x : F) :
    PairInt (contracted f x) := by
  intro y z
  refine ((centered_int y z).norm.mul_const ‖x‖).mono'
    (by unfold contracted centeredPair twoCoord; fun_prop) (.of_forall fun g => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((contracted_le b _ _).trans
    ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (b g)))) (norm_nonneg _)

theorem contracted_entry (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (x : F) (i j : I) :
    secondArray e (contracted f x) i j = slices e f i j x := by
  apply ext_inner_right ℝ
  intro y
  rw [slices_entry e c b,secondArray,coefficient,inner_avg (contracted_pair c b x _ _)]
  simp only [contracted,real_inner_smul_left,mul_comm]

theorem singleton_le (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (x : F) :
    (∑ j, ‖bundle e f j x‖^2) ≤ 2*⟪moment f,dyad x⟫ := by
  have m := (dyad_int c b).inner_const (𝕜 := ℝ) (dyad x)
  have l (g : F) : ‖contracted f x g‖^2 ≤ ⟪dyad (f g),dyad x⟫ := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (contracted_le b x g) 2
    rwa [Real.norm_eq_abs,sq_abs,← dyad_inner] at h
  have v : Integrable (fun g => ‖contracted f x g‖^2) (stdGaussian F) := by
    refine m.mono' (by unfold contracted; fun_prop) (.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact l _
  have h := quad_bessel e (contracted_pair c b x) v
  rw [moment,inner_avg (dyad_int c b)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_mono v m l) (by norm_num : (0:ℝ) ≤ 2))
  refine le_trans ?_ h
  simp only [bundle,bunch,stacked_norm,arraySq,contracted_entry e c b]
  exact sum_comm.le

end Sketch
end BGT.Gap.Power.Rotations
