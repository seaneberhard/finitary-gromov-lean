/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMetric

/-! The commutator contracts quadratically in the two displacements. -/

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


theorem ud.unit_mul (U V : Rot E) : ud (U*V) 1 ≤ ud U 1 + ud V 1 := by
  refine (ud.tri _ V _).trans ?_
  exact add_le_add (by simpa only [one_mul] using (ud.right V U 1).le) le_rfl

theorem ud.unit_rel (U V : Rot E) : ud (U⁻¹*V) 1 = ud U V := by
  rw [← ud.left U (U⁻¹*V) 1,mul_inv_cancel_left,mul_one,ud.symm]

theorem ud.unit_conj (U V : Rot E) : ud (U*V*U⁻¹) 1 = ud V 1 := by
  rw [← ud.right U,mul_assoc,inv_mul_cancel,mul_one,one_mul]
  simpa only [mul_one] using ud.left U V 1

theorem ud.quad (U V : Rot E) : ud ⁅U,V⁆ 1 ≤ 2*ud U 1*ud V 1 := by
  rw [ce.comm,ce,ud,ud,ud,map_mul,map_mul,map_one,
    show op U * op V - op V * op U =
      (op U - 1)*(op V - 1) - (op V - 1)*(op U - 1) by noncomm_ring]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    (by ring))

end Sketch
end BGT.Gap.Power.Rotations
