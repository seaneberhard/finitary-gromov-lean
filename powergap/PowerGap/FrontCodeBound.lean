/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalMetric

/-! The distance to a second word is determined up to small error by a four-dimensional record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


def lineCode (J K : E →L[ℝ] E) (x : E) (Y : Rot E) : fieldLine J K x :=
  (fieldLine J K x).orthogonalProjectionOnto (Y x)

theorem line_records (s : ScalarList J K) (f : forbidden J K Q = Q)
    (d : 12*(finrank ℝ Q+20) < finrank ℝ E) (p : 0 ≤ a)
    (u : GoodColumns J K Q (op X) a) (w : GoodColumns J K Q (op Y) a)
    (e : EnergyBound (Y⁻¹*X) ε) (m : 0 ≤ b) (price : 2*ε ≤ b^2)
    (h : x ∈ Qᗮ) (n : ‖x‖ = 1) :
    ‖op X-op Y‖ ≤ 3*‖lineCode J K x X-lineCode J K x Y‖ + 54*a+b := by
  unfold EnergyBound at e
  rw [relative_norm,relative_hs] at e
  have c := subtract_columns u w
  have q := recover_columns (M:=op X-op Y) d
    (show 0 ≤ ‖(fieldLine J K x).starProjection ((op X-op Y) x)‖ + 9*(2*a) by positivity)
    (fun _ i j => line_control s f (by omega) (by positivity) c i j h n) e m price
  rw [sub_apply,map_sub] at q
  change ‖op X-op Y‖ ≤ 3*(‖lineCode J K x X-lineCode J K x Y‖+9*(2*a))+b at q
  linarith only [q]

theorem line_cost (big : 120000000 ≤ t) :
    2*(tower t 22706000)⁻¹ ≤ ((tower t 22705000)⁻¹)^2 ∧
    54*(tower t 22710000)⁻¹+(tower t 22705000)⁻¹ ≤ (tower t 22704000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  refine ⟨inv_gap big (by decide) ((by norm_num : (2:ℝ) ≤ 80000).trans
    (tower_big h _ (by decide))) (by omega),?_⟩
  linarith only [inv_step big (by decide : 22705000 ≤ 22710000),
    inv_const big (by decide : 22704000 < 22705000) (by decide) (by norm_num : (55:ℝ) ≤ 80000)]

end Front
end BGT.Gap.Power.Rotations
