/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DecoupleQuadratic

/-! A bound on each singleton and mixed flattening controls the second degree of a rank-one field. The argument is independent of the dimension and of the group. -/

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

def outerField (f : F → F) (g : F) := dyad (f g)

def dyadArray (f : F → F) := secondArray e (outerField f)

def slices (f : F → F) := blocks (dyadArray e f)

def bundle (f : F → F) := bunch e (slices e f)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem outer_cont (c : Continuous f) : Continuous (outerField f) := dyad_cont.comp c

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem outer_bound (b : ∀ g, ‖f g‖ ≤ 1) (g : F) : ‖outerField f g‖ ≤ 1 := dyad_le (b g)

theorem outer_pair (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    PairInt (outerField f) := .bounded (outer_cont c) (outer_bound b)

theorem slices_entry (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (i j : I) (x y : F) :
    ⟪slices e f i j x,y⟫ =
      ∫ g, centeredPair (e i) (e j) g*(⟪f g,y⟫*⟪f g,x⟫) ∂stdGaussian F := by
  unfold slices blocks dyadArray secondArray coefficient
  rw [mat_inner,inner_avg (outer_pair c b (e i) (e j))]
  simp only [outerField,dyad,real_inner_smul_left,inner_tmul]

theorem slices_symm (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (i j : I) :
    adjoint (slices e f i j) = slices e f i j := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,real_inner_comm _ x,slices_entry e c b,slices_entry e c b]
  simp only [mul_comm]

theorem quad_criterion (c : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1) (p : 0 < r)
    (h : ∀ x, (∑ i, ‖bundle e f i x‖^2) ≤ a*‖x‖^2)
    (k : ∀ y, (∑ i, ‖adjoint (bundle e f i) y‖^2) ≤ b*‖y‖^2) :
    arraySq (dyadArray e f) ≤ 2*r+(2*(r^3)⁻¹*3)*((a+2*b)*arraySq (dyadArray e f)) := by
  have m := pull_int bisect_law (diff_int e (outer_cont c) (outer_bound w) (dyadArray e f))
  have z := double_series e (slices e f) (slices_symm e c w) h k m
    (by positivity : 0 ≤ 2*(r^3)⁻¹) (rotated_test e (secondArray_symm e (outerField f)) w p)
  unfold slices dyadArray at z
  rw [bunch_energy,rotate_dual e (outer_cont c) (outer_bound w)] at z
  exact z

end Sketch
end BGT.Gap.Power.Rotations
