/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLongWindow

/-! A projected pair of long row estimates in the symmetrized law. -/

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




theorem FieldDesign.long_rows [Nontrivial E]
    (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1)
    (y : Sketch.Shield Q (units4 J K) A₀ ε) {h : ℕ} (l : h ≤ 500000)
    (j : 10*u^h+17 ≤ momentOrder u (finrank ℝ E)) :
    (symLaw law).mean (scaledErrors u h 300000 (screen A₀ (units4 J K)) M N) ≤ 1/2 := by
  have pu := a.huge
  have i : power u 1700000 ≤ dR E := Nat.cast_le.mpr
    ((Nat.pow_le_pow_right (by omega) a.floor_log).trans (Nat.pow_log_le_self _ a.dim_pos.ne'))
  have b : power u 1600000 ≤ dR E := (Nat.cast_le.mpr (Nat.pow_le_pow_right
    (by omega : 0 < u) (by decide : 1600000 ≤ 1700000))).trans i
  have f := rank_discount (j := 0) (s := 1600000) a.huge i
    (show (0:ℝ) ≤ power u 0 by simp [power]) le_rfl (by decide)
  exact joined_scaled a.huge a.dim (m.adjusted a).sym (reversible_sym _) s y x z j i b f (by omega)

end Front
end BGT.Gap.Power.Rotations
