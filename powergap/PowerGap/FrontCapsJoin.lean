/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCaps

/-! When both children are controlled, their costs multiply on the same set of constrained words. -/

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

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}

open Submodule
variable [FiniteDimensional ℝ E] {V : Submodule ℝ E}

theorem Capped.both {a : Model V} {c : Model Vᗮ} {f : I → a.Letters} {g : I → c.Letters}
    (left : Capped s a f q P b) (right : Capped s c g q P b') :
    Capped s (a.combine c) (fun i => a.union c (f i) (g i)) q P (b+b') := by
  intro K _ u Y words motion
  have cost₁ : price u (fun i => a.act (a.leftPart c (Y i))) (1/4000) ≤ 2^b := by
    exact left u (fun i => a.leftPart c (Y i))
      (fun i hi => (words i hi).push (a.leftPart c) rfl (fun _ _ _ => rfl))
      (fun j hj => motion (.inl j) hj)
  have cost₂ : price u (fun i => c.act (a.rightPart c (Y i))) (1/4000) ≤ 2^b' := by
    exact right u (fun i => a.rightPart c (Y i))
      (fun i hi => (words i hi).push (a.rightPart c) rfl (fun _ _ _ => rfl))
      (fun j hj => motion (.inr j) hj)
  rw [pow_add]
  refine le_trans ?_ (Nat.mul_le_mul cost₁ cost₂)
  apply joint_cost
  intro i _ j _ e₁ e₂
  exact pair_bound e₁ e₂

end Front
end BGT.Gap.Power.Rotations
