/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerOptions

/-! The trace and spread assertion needed in the remaining range. -/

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


def SpreadStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 180000 → ∀ X ∈ normalRange D T q (heightN t l*n), TwoTraces J X →
    ∀ k ≤ 5750000, invPower t k ≤ |tau (P.starProjection*op X)| →
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), LightAt Y t 13200000 ∧
      invPower t (k+k+100000) ≤ |tau (P.starProjection*op Y)|

theorem Signal.grow (h : Signal D T J P t n q l k) (one : 1 ∈ D)
    (big : 120000000 ≤ t) (m : l ≤ j) : Signal D T J P t n q j k := by
  obtain ⟨X,x,w,v⟩ := h
  exact ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big m)) x,w,v⟩

theorem Advance.output (h : Advance D T J P t n q j w)
    (r : 3 ≤ l) (h₁ : l ≤ 130000) (x : X ∈ normalRange D T q (heightN t l*n))
    (a : LightAt X t j) (k₁ : k ≤ 40000000)
    (u : invPower t k ≤ |tau (P.starProjection*op X)|)
    (lo : m = 0 ∨ 4 ≤ m) (hi : m ≤ 13850001) (d : k+k+1001 ≤ w+m) :
    4 ≤ m ∧ Signal D T J P t n q (l+2) m := by
  obtain ⟨b,f⟩ := h l r h₁ X x a k k₁ u
  have g := f (m-4) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ m)] at g
  exact ⟨by omega,g⟩

theorem trace_min {k j t : ℕ} {x : ℝ} (u : invPower t k ≤ x)
    (v : invPower t j ≤ x) : invPower t (min k j) ≤ x := by
  rcases le_total k j with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

end Front
end BGT.Gap.Power.Rotations
