/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlNear

/-! Testing commutation against all field rotations fixing the exceptional space pointwise. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


theorem FieldDesign.admissible_error (m : FieldDesign t p D T J K Q law η)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (u : ‖M‖ ≤ 1)
    (fix : Fixed (D^n) id M ε)
    (le : reachField η (tower t 22830000) ≤ n) (v : Admissible Q J K X) :
    commError M X ≤ dR E*(tower t 22820000)⁻¹+2*ε := by
  have w : LawWords law D n := fun _ h =>
    pow_subset_pow_right one le (m.atom one h)
  have q : 2 ≤ t^13350000 := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) _)
  exact carry_perturb (m.test.degree_two q v u (inv_pos.mpr (tower_pos _ _)).le)
    (mean_carry_close w fix)

end Front
end BGT.Gap.Power.Rotations
