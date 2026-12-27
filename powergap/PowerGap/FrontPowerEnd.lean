/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerNext

/-! Termination of the iteration, conditional on the two remaining matrix implications. -/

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


theorem Selection.forbid [Nontrivial E] (a : Selection D T J P t n q)
    (h : HighLaw D T J t n q) (p : SpreadStep D T J P t n q)
    (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^53999000 < finrank ℝ E) : False := by
  have step {l k m : ℕ} (w : Signal D T J P t n q l k)
      (r : 3 ≤ l) (u : l ≤ 120000) (d : Improves k m) :=
    (w.balance h s v big g base one high r (by omega)).next a p one big r u d
  have b := step a.1 (by decide) (by decide) (by unfold Improves; decide : Improves 15560001 13700000)
  have c := step b.2 (by decide) (by decide) (by unfold Improves; decide : Improves 13700000 10500000)
  have d := step c.2 (by decide) (by decide) (by unfold Improves; decide : Improves 10500000 6500000)
  have e := step d.2 (by decide) (by decide) (by unfold Improves; decide : Improves 6500000 5990000)
  have f := step e.2 (by decide) (by decide) (by unfold Improves; decide : Improves 5990000 5640000)
  have r := step f.2 (by decide) (by decide) (by unfold Improves; decide : Improves 5640000 5190000)
  have w := step r.2 (by decide) (by decide) (by unfold Improves; decide : Improves 5190000 3400000)
  have x := step w.2 (by decide) (by decide) (by unfold Improves; decide : Improves 3400000 0)
  exact (by decide : ¬4 ≤ 0) x.1

end Front
end BGT.Gap.Power.Rotations
