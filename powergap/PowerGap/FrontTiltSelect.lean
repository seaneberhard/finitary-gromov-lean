/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTiltMoment

/-! One choice of rotation controls any prescribed finite positive sum. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}


theorem some_weighted {Ω : Type} {U : Finset Ω} (ne : U.Nonempty) (h : Ω → I → ℝ)
    (c : I → ℝ) (p : ∀ i ∈ s, 0 ≤ w₀ i)
    (v : ∀ i ∈ s, ∑ j ∈ U, h j i ≤ (U.card:ℝ)*c i) :
    ∃ j ∈ U, ∑ i ∈ s, w₀ i*h j i ≤ ∑ i ∈ s, w₀ i*c i := by
  by_contra! z
  have l := Finset.sum_lt_sum_of_nonempty ne z
  rw [sum_const,nsmul_eq_mul,sum_comm,Finset.mul_sum] at l
  apply l.not_ge
  apply sum_le_sum
  intro i m
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (v i m) (p i m)

theorem SphereAverage.select (h : SphereAverage Q J K a ρ T)
    (V : Rot E) (p : ∀ i ∈ s, ‖f i‖ ≤ 1) (q : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (u : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ X, Admissible Q J K X ∧
      (∑ i ∈ s, w₀ i * exp (a*⟪f i,(V*X*V⁻¹) (g i)⟫)) ≤
      ∑ i ∈ s, w₀ i * exp (a*ρ + a*⟪tilted Q V (f i),g i⟫ +
        a^2/(finrank ℝ Qᗮ:ℝ)*(‖f i‖^2-‖tilted Q V (f i)‖^2)) := by
  obtain ⟨X,m,k⟩ := some_weighted h.1 (fun X i => exp (a*⟪f i,(V*X*V⁻¹) (g i)⟫))
    _ u (fun i j => h.tilt V (p i j) (q i j))
  exact ⟨X,h.2.1 _ m,k⟩

end Front
end BGT.Gap.Power.Rotations
