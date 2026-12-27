/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSelectBoost

/-! The retained set respects the shorter input scale. -/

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
theorem RangePair.kept (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D) (lo : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t (l+1)*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t l)
  rw [mul_assoc] at h
  exact range_le one (by omega) e

def Advance (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q j w : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 130000 → ∀ X ∈ normalRange D T q (heightN t l*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| →
    w < k+k+1+1000 ∧ ∀ i ≤ 13849997, k+k+1 ≤ w+(i+2) → Signal D T J P t n q (l+2) (i+4)

end Front
end BGT.Gap.Power.Rotations
