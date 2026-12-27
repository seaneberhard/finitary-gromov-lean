/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRangeNet

/-! A uniform polynomial ceiling on the number of bits at the chosen fine resolution. -/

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


omit [DecidableEq (Rot E)] in
theorem range_volume (big : 120000000 ≤ t) (g : ProbeSpace t)
    (dim : finrank ℝ E ≤ t^58260000) (ap : UDSeparated A₁ (2*gridTheta t)) :
    A₁.card ≤ 2^(t^139220000) := by
  have p : 0 < gridTheta t := inv_pos.mpr (tower_pos _ _)
  have h := (grid_fit big g).2.2
  have v : 1+gridTheta t ≤ (2:ℝ)^(t^22680000)*gridTheta t := by linarith only [h]
  have c := ball_count A₁ (fun x => op x) p v (fun x _ => norm_op x)
    (fun x i y j e => (two_mul _).symm.le.trans (ap _ i _ j e).le)
  rw [BGT.Walks.end_dim] at c
  refine c.trans (Nat.pow_le_pow_right (by decide) ?_)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 2)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega : 0 < t) (by decide)

end Front
end BGT.Gap.Power.Rotations
