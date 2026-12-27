/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyError

/-! The one-step increase in odds using the two nets and the common projection. -/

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

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}


theorem ascend_projected (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 700000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^50000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t 300000*n)) (ne : A₁.Nonempty)
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t 90000000 ≤ level P A₁)
    (gap : invPower t 1000 < 1-level P A₁) (odds : b*(1-level P A₁) ≤ level P A₁) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ 2^(2*k+t^4)*C.card ∧
      level P A₁ ≤ level P C ∧ (15999/8000)*b*(1-level P C) ≤ level P C := by
  obtain ⟨ep,le,st,d,f,loss,h⟩ := score_values big low (level_le P ne)
  have z := grid_fit big g
  have r : 2*(2*gridTheta t) ≤ 1/10^11 := by linarith only [z.1]
  have pp : 0 ≤ (tower t 20000)⁻¹ := (inv_pos.mpr (tower_pos _ _)).le
  simp only [invPower,power,Nat.cast_pow] at loss
  obtain ⟨U,u,l⟩ := middle_choice big one sym law c ne pp (by positivity) loss
  obtain ⟨a,into,cl⟩ := round_window big one sym net w u
  have j : A₂.card^2 ≤ 2^(2*k)*(A₁ ×ˢ A₁).card := by
    rw [card_product,two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq A₂.card).le.trans (Nat.mul_le_mul cost cost)
  obtain ⟨C,v,s,p,y⟩ := forecast_gain ne far r f le ep st cl into
    (by positivity) j (energy_pay big k d) l
  exact ⟨C,v,s,p,score_odds (level_nn _ _) gap (level_le _ s) ep.le le_rfl
    (invPower_pos (by omega) _).le h y odds⟩

end Front
end BGT.Gap.Power.Rotations
