/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCommMean

/-! The cost of exceptional atoms is below the squared projected trace. -/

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

omit [DecidableEq (Rot E)]


theorem comm_gain (big : 120000000 ≤ t) (lo : k ≤ 5750000)
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) (r : a^2 ≤ b+(tower t 10000)⁻¹)
    (p : δ ≤ (power t 12500000)⁻¹) :
    invPower t (k+k+100000) ≤ b-δ := by
  have q : 6000001 ≤ t := by omega
  have u : (tower t 10000)⁻¹ ≤ invPower t 100000000 :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big)
  have v := (seed_algebra big (by omega : k ≤ 40000000) h).trans r
  have j (i : ℕ) (d : k+k+1 < i) := invPower_gain q d (by norm_num : (3:ℝ) ≤ 6000001)
  change δ ≤ invPower t 12500000 at p
  linarith only [j 100000000 (by omega),j 12500000 (by omega),j (k+k+100000) (by omega),p,u,v]

end Front
end BGT.Gap.Power.Rotations
