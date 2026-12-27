/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCaptureScale

/-! A common subspace compatible with real, complex or quaternionic scalar structure. -/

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
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E} {D : Finset (Rot E)}
  {r m : ℕ}

theorem field_capture (jk : ScalarList J K) (cj : ∀ U ∈ D, J*op U = op U*J)
    (ck : ∀ U ∈ D, K*op U = op U*K)
    (hard : Rigid D (fun U => op U) r ρ) (rank : 5*r ≤ finrank ℝ E)
    (big : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (ep : 0 ≤ η) (small : (m:ℝ)^30*η ≤ ρ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ forbidden J K Q = Q ∧
      Fixed D id Q.starProjection ((m:ℝ)^30*η) ∧
      Captures D id r η ((m:ℝ)⁻¹+(m:ℝ)⁻¹) Q := by
  obtain ⟨u,v,w,k,l⟩ := capture_scale big (by positivity) dim ep
  have pos : 0 < (m:ℝ) := by linarith
  have one : 1 ≤ (m:ℝ) := by linarith
  have y := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one
    (by decide : 16 ≤ (30:ℕ))) ep).trans small
  have c : CaptureBudget D id r (m^4) ρ η ((m:ℝ)^10)⁻¹ (m:ℝ)⁻¹ := by
    refine ⟨hard,by omega,ep,by positivity,?_,by positivity,?_,?_⟩
    all_goals rw [Nat.cast_pow]
    · exact u.trans y
    · exact w
    · exact k
  obtain ⟨P,a,b,d⟩ := c.stable
  have e : Fixed D id P.starProjection ((m:ℝ)^16*η) := by
    intro U hu
    have i := d U hu
    rw [Nat.cast_pow] at i
    exact i.trans u
  obtain ⟨Q,rk,eq,f,x⟩ := StableRefine jk cj ck hard rank a e
    (inv_pos.mpr (pow_pos pos 10)) (v.trans small)
  exact ⟨Q,rk,eq,fun U hu => (f U hu).trans v,b.pull (by positivity) x l⟩


end Front
end BGT.Gap.Power.Rotations
