/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinMass

/-! Coordinates of the reduced density and the two-sided projection estimate for a flat marginal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

abbrev Twin (A : Type) := (A ⊕ A) ⊕ Unit

def twinEquiv (A D : Type) :
    (Twin A → D) ≃ ((A → D) × (A → D)) × D :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.funUnique Unit _))

theorem twin_card (A : Type) [Fintype A] : Fintype.card (Twin A) = 2*Fintype.card A+1 := by
  simp [Twin,two_mul]

def twinRows (x : Twin s → D) : E :=
  mat (mixedRows (splitSet s D) v v ((twinEquiv s D x).1)) (b (twinEquiv s D x).2)

variable (c : OrthonormalBasis (Twin s → D) ℝ F)

omit [DecidableEq D] in
theorem twin_norm : ‖pack c (twinRows b s v)‖^2 = purity (splitSet s D) v := by
  rw [pack_norm,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type,← mixedMass_self]
  simp only [mixedMass,twinRows,Equiv.apply_symm_apply,pair_norm b]

omit [DecidableEq D] in
theorem twin_project (M : E →L[ℝ] E) :
    ‖firstOp M (pack c (twinRows b s v))‖^2 = mixedMass (splitSet s D) (M ∘ v) v := by
  rw [pair_norm c,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [mixedMass,first_mixed,pair_norm b,first_apply,pack_at,twinRows,Equiv.apply_symm_apply]

omit [DecidableEq D] in
theorem twin_mass (P : Submodule ℝ E) :
    ‖pack c (twinRows b s v)‖^2 ≤ 2*‖firstOp Pᗮ.starProjection (pack c (twinRows b s v))‖^2 +
      ((finrank ℝ P:ℝ)*‖mat (raw v)‖)^2 := by
  rw [twin_norm,twin_project]
  refine (purity_split (splitSet s D) v P).trans
    (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ?_ _))
  let d := EuclideanSpace.basisFun (I → D) ℝ
  have t := pow_le_pow_left₀ (norm_nonneg _) (first_rank P (pack d v)) 2
  rw [pair_norm d,mul_pow,Real.sq_sqrt (by positivity),← marginal_norm,pack_cov] at t
  simpa only [first_apply,pack_at] using t

end Sketch
end BGT.Gap.Power.Rotations
