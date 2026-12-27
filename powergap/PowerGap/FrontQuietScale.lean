/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuiet

/-! The error in the two-summand approximation is negligible at the chosen word length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r y : ℕ} {t : Finset I}

omit [FiniteDimensional ℝ E] in
theorem quiet_scale (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹) :
    ρ < 1 ∧ (p:ℝ)^4*(2*ρ) ≤ 1/80000 ∧
    (p:ℝ)^4*(2*ρ)+((p:ℝ)^8)⁻¹ ≤ ((p:ℝ)^7)⁻¹ := by
  have a : 1 ≤ (p:ℝ) := by linarith
  have e : 2 ≤ (p:ℝ)^1 := by rw [pow_one]; linarith
  have small : (p:ℝ)^4*(2*ρ) ≤ ((p:ℝ)^8)⁻¹ := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left tiny (by positivity)).trans ?_
    exact pay_inv a (by rw [pow_succ _ 4]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity) : (p:ℝ)^4*2 ≤ (p:ℝ)^5)
      (by decide)
  refine ⟨lt_of_le_of_lt (tiny.trans (inv_small big (by decide))) (by norm_num),
    small.trans (inv_small big (by decide)),?_⟩
  exact (add_le_add small le_rfl).trans ((two_mul _).symm.le.trans (pay_inv a e (by decide)))

variable [Finite I] [DecidableEq (Rot E)]

theorem Force.near_corner (h : Force s B q r y p ρ) (sub : Shrink s t (2^(r*y)))
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r ≤ finrank ℝ E) (small : finrank ℝ Pᗮ ≤ q)
    (u : Preserves t B Z P δ) (v : Preserves t B Z Pᗮ δ)
    (d : 0 ≤ δ) (fit : 4*δ ≤ ρ) :
    ∃ V ⊆ (relatives t B)^(p^4), UDSeparated V (1/10000) ∧
      2^(finrank ℝ E*y) < V.card ∧ ∀ X ∈ V, Quiet P X (((p:ℝ)^7)⁻¹) := by
  obtain ⟨top,gap,slack⟩ := quiet_scale big tiny
  have low : δ < 1 := by linarith
  obtain ⟨D,w⟩ := u.letters d low
  obtain ⟨T,z⟩ := v.letters d low
  exact h.quiet sub cost small w z (by positivity) (by linarith only [fit]) gap slack


end Front
end BGT.Gap.Power.Rotations
