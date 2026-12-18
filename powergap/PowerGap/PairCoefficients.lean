/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticField

/-! The second Gaussian coefficient pairs exactly with centered quadratic forms. All sums are finite. -/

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

def PairInt (H : F → E) :=
  ∀ x y : F, Integrable (fun g => centeredPair x y g • H g) (stdGaussian F)

omit [FiniteDimensional ℝ E] [BorelSpace F] in
theorem PairInt.sub {J : F → E} (a : PairInt H) (b : PairInt J) :
    PairInt (fun g => H g-J g) := by
  intro x y
  simp_rw [smul_sub]
  exact int_sub (a _ _) (b _ _)

omit [FiniteDimensional ℝ E] in
theorem PairInt.constant (v : E) : PairInt (fun _ : F => v) :=
  fun x y => (centered_int x y).smul_const v

theorem PairInt.bounded (c : Continuous H) (b : ∀ g, ‖H g‖ ≤ 1) : PairInt H := by
  intro x y
  refine (centered_int x y).norm.mono' (by unfold centeredPair twoCoord; fun_prop)
    (.of_forall fun g => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (b g)

omit [FiniteDimensional ℝ E] [BorelSpace F] in
theorem coeff_sub {J : F → E} (a : PairInt H) (b : PairInt J) (x y : F) :
    coefficient (fun g => H g-J g) x y = coefficient H x y-coefficient J x y := by
  simp only [coefficient,smul_sub]
  rw [integral_sub (a _ _) (b _ _)]

theorem coeff_const (v : E) (x y : F) : coefficient (fun _ : F => v) x y = 0 := by
  rw [coefficient,integral_smul_const,centered_mean,zero_smul]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E] in
theorem chaos_pair_eq (H : F → E) (L : I → I → E) (g : F) :
    ⟪H g,chaos e L g⟫ = ∑ i, ∑ j, ⟪centeredPair (e i) (e j) g • H g,L i j⟫ := by
  simp only [chaos_eq,inner_sum,real_inner_smul_left,real_inner_smul_right]

omit [FiniteDimensional ℝ E] [BorelSpace F] in
theorem chaos_pair_int (a : PairInt H) (L : I → I → E) :
    Integrable (fun g => ⟪H g,chaos e L g⟫) (stdGaussian F) := by
  simp_rw [chaos_pair_eq]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (a _ _).inner_const _

omit [BorelSpace F] in
theorem chaos_pair (a : PairInt H) (L : I → I → E) :
    (∫ g, ⟪H g,chaos e L g⟫ ∂stdGaussian F) = ∑ i, ∑ j, ⟪secondArray e H i j,L i j⟫ := by
  simp_rw [chaos_pair_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (a (e i) (e j)).inner_const (L i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (a (e i) (e j)).inner_const (L i j))]
  exact sum_congr rfl fun j _ => (inner_avg (a (e i) (e j)) (L i j)).symm

end Sketch
end BGT.Gap.Power.Rotations
