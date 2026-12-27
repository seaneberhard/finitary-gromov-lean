/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairDist
public import PowerGap.LocalChunkAll
public import PowerGap.LocalChunkCell

/-! An isometric representation of a product of orthogonal groups on the current block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

structure Space where
  pts : Type
  [norm : NormedAddCommGroup pts]
  [inner : InnerProductSpace ℝ pts]
  [finite : FiniteDimensional ℝ pts]

attribute [instance] Space.norm Space.inner Space.finite

structure Model (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  idx : Type
  fin : Fintype idx
  block : idx → Space
  act : (∀ j, Rot (block j).pts) →* Rot E
  metric : ∀ x y (r : ℝ), 0 ≤ r →
    (‖op (act x)-op (act y)‖ ≤ r ↔ ∀ j, ‖op (x j)-op (y j)‖ ≤ r)

attribute [instance] Model.fin

namespace Model

abbrev Letters (m : Model E) := ∀ j, Rot (m.block j).pts

def single (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Model E where
  idx := Unit
  fin := inferInstance
  block := fun _ => { pts := E }
  act := { toFun := fun x => x (), map_one' := rfl, map_mul' := fun _ _ => rfl }
  metric := by
    intro x y r _
    constructor
    · intro h j
      cases j
      exact h
    exact fun h => h ()

end Model

end Front
end BGT.Gap.Power.Rotations
