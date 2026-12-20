/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlanePolar
public import PowerGap.LocalBlockActions
public import PowerGap.Cap

/-! The subgroup preserving the chosen subspaces acts by orthogonal transformations on each one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

omit [FiniteDimensional ℝ E]
variable {I : Type} {R : I → Submodule ℝ E}

def actsInside (P : Submodule ℝ E) (U : Rot E) :=
  ∃ V : Rot P, Shadows P.subtypeₗᵢ U V 0

theorem acts_one (P : Submodule ℝ E) : actsInside P 1 := by
  refine ⟨1,fun v => ?_⟩
  change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
  simp

def actionAt (P : Submodule ℝ E) (U : Rot E) : Rot P :=
  if h : actsInside P U then Classical.choose h else 1

theorem actsInside.witness (h : actsInside P U) :
    Shadows P.subtypeₗᵢ U (actionAt P U) 0 := by
  rw [actionAt,dite_eq_left h]
  exact Classical.choose_spec h

theorem actsInside.eq (h : actsInside P U) (v : P) :
    U (v:E) = (actionAt P U v : E) := by
  have e := h.witness v
  rw [zero_mul] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

def subspaceGroup (R : I → Submodule ℝ E) : Subgroup (Rot E) where
  carrier := {U | ∀ i, actsInside (R i) U}
  one_mem' := fun i => acts_one _
  mul_mem' := by
    intro U V h k i
    refine ⟨actionAt (R i) U * actionAt (R i) V,?_⟩
    have p := (h i).witness.mul (k i).witness
    rwa [add_zero] at p
  inv_mem' := by
    intro U h i
    exact ⟨_,(h i).witness.symm⟩

theorem actions_inside (R : I → Submodule ℝ E) :
    Actions (subspaceGroup R) (fun i => actionAt (R i)) := by
  constructor
  · intro i
    ext v
    exact ((acts_one (R i)).eq v).symm
  intro i U V h k
  have b : actsInside (R i) (U*V) := (subspaceGroup R).mul_mem h k i
  have c : actsInside (R i) U := h i
  have d : actsInside (R i) V := k i
  ext v
  change (actionAt (R i) (U*V) v : E) = (actionAt (R i) U (actionAt (R i) V v) : E)
  rw [← b.eq,← c.eq,← d.eq]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
