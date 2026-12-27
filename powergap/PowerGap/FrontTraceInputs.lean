/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTraceRates

/-! Large separated families and the alternatives after projected ascent. -/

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


def Packet (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j : ℕ) : Prop :=
  ∃ C, C ⊆ normalRange D T q (heightN t 300000*n) ∧ HSSeparated C (1/10^11) ∧
    2^(H/2) ≤ C.card ∧ invPower t j ≤ level P C

def Boost (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H k w : ℕ) : Prop :=
  w < k+k+1+1000 ∧
  ∀ j : ℕ, k+k+1 ≤ w+(j+2) → Packet D T P t n q H (j+3)

omit [FiniteDimensional ℝ E] in
theorem RangePair.conjugates (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t 300000*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t 200000)) (by decide)
    (by decide : 200000 < 300000) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t 200000)
  rw [mul_assoc] at h
  exact range_le one (by omega) e

end Front
end BGT.Gap.Power.Rotations
