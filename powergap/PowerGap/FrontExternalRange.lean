/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExternalPrice

/-! The relative word stays inside the normal window. -/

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


omit [FiniteDimensional ℝ E] in
theorem range_turn (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q l) (y : Z ∈ D^(k*q))
    (big : 120000000 ≤ t) (hl : l ≤ heightN t 22690000)
    (hk : k ≤ heightN t 22690000) :
    turnComm X Z ∈ normalRange D T q (heightN t 22700000) := by
  have r := range_act one sym x (word_inv sym y)
  rw [inv_inv] at r
  refine range_le one ?_ (range_mul one (range_inv sym x) r)
  have w := height_factor big (le_refl (heightN t 22690000)) (by decide)
    (by decide : 22690000 < 22700000) (by decide : 4 ≤ 80000)
  omega

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem external_rank (big : 120000000 ≤ t) (high : t^53999000 < finrank ℝ E)
    (rank : finrank ℝ Q ≤ t^53935000) : 10000*dR Q ≤ dR E := by
  have u : 10000*finrank ℝ Q ≤ finrank ℝ E := calc
    _ ≤ t*t^53935000 := Nat.mul_le_mul (by omega) rank
    _ = t^53935001 := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 53935001 ≤ 53999000)).trans high.le
  unfold dR
  exact_mod_cast u

end Front
end BGT.Gap.Power.Rotations
