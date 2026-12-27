/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontModel

/-! Products of the two diagonal models, with all original indices retained. -/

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

open Submodule
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
namespace Model

abbrev leftPart (m : Model P) (n : Model Pᗮ)
    (x : ∀ j, Rot (Sum.elim m.block n.block j).pts) : m.Letters :=
  fun j => x (.inl j)

abbrev rightPart (m : Model P) (n : Model Pᗮ)
    (x : ∀ j, Rot (Sum.elim m.block n.block j).pts) : n.Letters :=
  fun j => x (.inr j)

def combine (m : Model P) (n : Model Pᗮ) : Model E where
  idx := m.idx ⊕ n.idx
  fin := inferInstance
  block := Sum.elim m.block n.block
  act := {
    toFun := fun x => pair P (m.act (m.leftPart n x)) (n.act (m.rightPart n x))
    map_one' := by
      change pair P (m.act 1) (n.act 1) = 1
      rw [map_one,map_one,pair_one]
    map_mul' := by
      intro x y
      change pair P (m.act ((m.leftPart n x) * (m.leftPart n y)))
        (n.act ((m.rightPart n x) * (m.rightPart n y))) = _
      rw [map_mul,map_mul,pair_mul]
  }
  metric := by
    intro x y r b
    change (‖op (pair P (m.act (m.leftPart n x)) (n.act (m.rightPart n x))) -
      op (pair P (m.act (m.leftPart n y)) (n.act (m.rightPart n y)))‖ ≤ r ↔ _)
    constructor
    · intro h
      obtain ⟨u,v⟩ := pair_sides h
      rintro (j|j)
      · exact (m.metric _ _ r b).mp u j
      exact (n.metric _ _ r b).mp v j
    intro h
    exact pair_bound ((m.metric _ _ r b).mpr (fun j => h (.inl j)))
      ((n.metric _ _ r b).mpr (fun j => h (.inr j)))

def union (m : Model P) (n : Model Pᗮ) (x : m.Letters) (y : n.Letters) :
    (m.combine n).Letters
  | .inl j => x j
  | .inr j => y j

theorem act_union (m : Model P) (n : Model Pᗮ) (x : m.Letters) (y : n.Letters) :
    (m.combine n).act (m.union n x y) = pair P (m.act x) (n.act y) := rfl

end Model

end Front
end BGT.Gap.Power.Rotations
