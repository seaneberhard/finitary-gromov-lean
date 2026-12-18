/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SquareField

/-! Removing the mean and one half of the recovered quadratic array gives a field orthogonal to constants and centered quadratic forms. -/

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
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b r s : ℝ} {G H J : F → E}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

def offMean (H : F → E) (g : F) := H g-gaussMean H

def quadPart (H : F → E) (g : F) := (1/2:ℝ) • chaos e (secondArray e H) g

def higher (H : F → E) (g : F) := offMean H g-quadPart e H g

structure OrthogonalTail (H : F → E) : Prop where
  reg : SquareField H
  pair : PairInt H
  centered : gaussMean H = 0
  coeffs : ∀ i j, secondArray e H i j = 0

omit [BorelSpace F] in
theorem PairInt.smul (p : PairInt H) (a : ℝ) : PairInt (fun g => a • H g) := by
  intro x y
  simp_rw [smul_comm _ a]
  exact (p x y).smul a

omit [BorelSpace F] in
theorem coeff_smul (H : F → E) (a : ℝ) (i j : I) :
    secondArray e (fun g => a • H g) i j = a • secondArray e H i j := by
  simp only [secondArray,coefficient,smul_comm _ a,integral_smul]

omit [BorelSpace F] in
theorem SquareField.off (c : SquareField H) : SquareField (offMean H) :=
  c.sub (.const _)

theorem chaos_square (L : I → I → E) : SquareField (chaos e L) :=
  ⟨chaos_cont e _,chaos_int e _,chaos_sq_int e _⟩

theorem quadPart_square (H : F → E) : SquareField (quadPart e H) :=
  (chaos_square e _).smul _

theorem higher_square (c : SquareField H) : SquareField (higher e H) :=
  c.off.sub (quadPart_square e H)

variable [FiniteDimensional ℝ E]

omit [BorelSpace F] in
theorem off_centered (c : SquareField H) : gaussMean (offMean H) = 0 := by
  unfold gaussMean offMean
  rw [integral_sub c.int (integrable_const _)]
  simp [gaussMean]

theorem quadPart_mean (H : F → E) : gaussMean (quadPart e H) = 0 := by
  unfold gaussMean quadPart
  rw [integral_smul,chaos_mean,smul_zero]

theorem higher_centered (c : SquareField H) : gaussMean (higher e H) = 0 := by
  unfold higher gaussMean
  rw [integral_sub c.off.int (quadPart_square e H).int]
  exact sub_eq_zero.mpr ((off_centered c).trans (quadPart_mean e H).symm)

theorem higher_tail (c : SquareField H) (p : PairInt H) : OrthogonalTail e (higher e H) := by
  have u : PairInt (offMean H) := p.sub (.constant _)
  have v : PairInt (quadPart e H) := (chaos_pairInt e _).smul _
  refine ⟨higher_square e c,u.sub v,higher_centered e c,fun i j => ?_⟩
  change coefficient (fun g => offMean H g-quadPart e H g) (e i) (e j) = 0
  rw [coeff_sub u v,sub_eq_zero]
  change coefficient (fun g => H g-gaussMean H) (e i) (e j) =
    secondArray e (fun g => (1/2:ℝ) • chaos e (secondArray e H) g) i j
  rw [coeff_sub p (.constant _),coeff_const,sub_zero,coeff_smul,chaos_array,
    secondArray_symm e H j i,← two_smul ℝ,smul_smul]
  norm_num [secondArray]

end Sketch
end BGT.Gap.Power.Rotations
