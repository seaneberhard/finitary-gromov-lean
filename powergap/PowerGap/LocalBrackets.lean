/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMetric

/-! Two commutator identities in the bi-invariant operator metric. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


theorem ce.move (U V : Rot E) : ud (U*V*U⁻¹) V = ce U V := by
  rw [← ud.right U,mul_assoc (U*V),inv_mul_cancel,mul_one,ce]

theorem ce.conj (U V W : Rot E) :
    ce (U*V*U⁻¹) W = ce V (U⁻¹*W*U) := by
  rw [ce,← ud.left U⁻¹,← ud.right U,
    show U⁻¹*(U*V*U⁻¹*W)*U = V*(U⁻¹*W*U) by group,
    show U⁻¹*(W*(U*V*U⁻¹))*U = U⁻¹*W*U*V by group,ce]

theorem ce.bracket_mul (U V W Z : Rot E) :
    ce ⁅U*V,W⁆ Z ≤ ce ⁅U,W⁆ Z + ce ⁅V,W⁆ (U⁻¹*Z*U) := by
  rw [show ⁅U*V,W⁆ = U*⁅V,W⁆*U⁻¹*⁅U,W⁆ by simp only [commutatorElement_def]; group,
    ← ce.conj,add_comm]
  apply ce.mul

theorem ud.bracket_shift (U X Y : Rot E) : ud ⁅U*X,Y⁆ ⁅X,Y⁆ = ce U (X*Y*X⁻¹) := by
  rw [← ud.right Y,← ce.move]
  congr 1 <;> simp only [commutatorElement_def] <;> group

theorem ce.nested (U X Y : Rot E) :
    ce U ⁅X,Y⁆ ≤ ce ⁅U,X⁆ (X*(U*Y*U⁻¹)*X⁻¹) + ce ⁅U,Y⁆ (Y*X*Y⁻¹) := by
  have k := ud.bracket_shift ⁅U,X⁆ X (U*Y*U⁻¹)
  rw [show ⁅⁅U,X⁆*X,U*Y*U⁻¹⁆ = U*⁅X,Y⁆*U⁻¹ by simp only [commutatorElement_def]; group] at k
  have l := ud.bracket_shift ⁅U,Y⁆ Y X
  rw [show ⁅⁅U,Y⁆*Y,X⁆ = ⁅X,U*Y*U⁻¹⁆⁻¹ by simp only [commutatorElement_def]; group,
    show ⁅Y,X⁆ = ⁅X,Y⁆⁻¹ by simp only [commutatorElement_def]; group,ud.inv] at l
  rw [← ce.move U ⁅X,Y⁆,← k,← l]
  apply ud.tri

end Sketch
end BGT.Gap.Power.Rotations
