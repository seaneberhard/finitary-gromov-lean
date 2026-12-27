/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRootOrders

/-! Matching the measured moment range to the hypotheses of the small rotation argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem RootWindow.precision (a : RootWindow t u) (tp : 0 < t) :
    tower t 22726000 ≤ tower u 758469 ∧ tower u 758469 ≤ tower t 22820000 := by
  unfold tower
  exact ⟨pow_le_pow_right₀ (by norm_num) (a.lower (by decide)),
    pow_le_pow_right₀ (by norm_num) (a.upper tp (by decide))⟩

theorem FieldDesign.moments (m : FieldDesign t p D T J K Q law η)
    (a : RootWindow t u) (tp : 0 < t) (dp : 0 < finrank ℝ E) (dim : finrank ℝ E ≤ t^58260000) :
    MomentLaw law u Q J K := by
  intro V v Ω _ ord x y h g
  exact (m.test V v (ord.trans (a.order tp dp dim)) x y h g).trans
    (inv_anti₀ (tower_pos _ _) (a.precision tp).2)

end Front
end BGT.Gap.Power.Rotations
