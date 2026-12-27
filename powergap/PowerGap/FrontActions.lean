/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontModel

/-! Recovering all the product actions from one faithful action. -/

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

namespace Model
variable (m : Model E)

theorem injective : Function.Injective m.act := by
  intro x y e
  have b := (m.metric x y 0 le_rfl).mp (by rw [e,sub_self,norm_zero])
  funext j
  have eq := sub_eq_zero.mp (norm_le_zero_iff.mp (b j))
  ext v
  exact DFunLike.congr_fun eq v

def readAt (j : m.idx) (X : Rot E) : Rot (m.block j).pts := Function.invFun m.act X j

theorem read_act (j : m.idx) (x : m.Letters) : m.readAt j (m.act x) = x j := by
  unfold readAt
  rw [Function.leftInverse_invFun m.injective x]

theorem actions : Actions m.act.range m.readAt := by
  constructor
  · intro j
    simpa only [map_one,Pi.one_apply] using m.read_act j 1
  intro j X Y hx hy
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  rw [← map_mul,m.read_act,m.read_act,m.read_act]
  rfl

theorem detect {X Y : Rot E} (hx : X ∈ m.act.range) (hy : Y ∈ m.act.range)
    (b : 0 ≤ δ) :
    ud X Y ≤ δ ↔ ∀ j, ud (m.readAt j X) (m.readAt j Y) ≤ δ := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  simp only [m.read_act]
  exact m.metric x y _ b

theorem contract (j : m.idx) (X : Rot E) (hx : X ∈ m.act.range)
    (Y : Rot E) (hy : Y ∈ m.act.range) :
    ud (m.readAt j X) (m.readAt j Y) ≤ ud X Y :=
  (m.detect hx hy (norm_nonneg _)).mp le_rfl j

end Model

end Front
end BGT.Gap.Power.Rotations
