/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoordinateRows

/-! The scalar filter on a rotation and the common degree bound for all its translates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

def angleBasis (U : Rot E) := (exists_diagonal (cosOp_symm U)).choose
def angleValues (U : Rot E) := (exists_diagonal (cosOp_symm U)).choose_spec.choose

theorem angle_diag (U : Rot E) : Diagonal (angleBasis U) (cosOp U) (angleValues U) :=
  (exists_diagonal (cosOp_symm U)).choose_spec.choose_spec

theorem angleValues_unit (U : Rot E) (i) : |angleValues U i| ≤ 1 :=
  cosOp_unit (angle_diag U) i

theorem angleValues_one : angleValues (1 : Rot E) = 1 := by
  ext i
  let b := angleBasis (1 : Rot E)
  have c := (angle_diag (1 : Rot E)).eval i
  rw [cosOp_one] at c
  apply smul_left_injective ℝ (b.orthonormal.ne_zero i)
  exact c.symm.trans (one_smul ℝ (b i)).symm

def angleFilter (h q : ℕ) (U : Rot E) := powerFilter h q (angleValues U)

variable {h q : ℕ}

theorem angleFilter_unit (p : 0 < q) (lim : h ≤ finrank ℝ E) (U : Rot E) :
    |angleFilter h q U| ≤ 1 :=
  filter_unit (by rwa [Fintype.card_fin]) (angleValues_unit U) p

theorem angleFilter_one (p : 0 < q) (lim : h ≤ finrank ℝ E) :
    angleFilter h q (1 : Rot E) = 1 := by
  rw [angleFilter,angleValues_one]
  exact filter_one p (by rwa [Fintype.card_fin])

theorem angleFilter_degree {I : Type} {W : Submodule ℝ (I → ℝ)}
    (f : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (lim : h ≤ finrank ℝ E) (q : ℕ) :
    (fun i => angleFilter h q (g⁻¹*f i)) ∈ W^((q-1)*finrank ℝ E*h) := by
  have p := cosine_lift f rows g _ _ fun i => angle_diag (g⁻¹*f i)
  have a := filter_degree (stdOrthonormalBasis ℝ E) _ one _ p h q (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations
