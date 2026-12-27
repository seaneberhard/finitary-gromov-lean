/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignSpace

/-! Finite subgaussian averages on every orbit in the good space. -/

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


theorem shift_average {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → I → ℝ) (p : 0 ≤ a)
    (u : ∀ w, b ≤ a * ∑ i ∈ s, f w i)
    (v : ∀ i ∈ s, ∑ w, f w i ≤ (Fintype.card Ω:ℝ)*δ) :
    b ≤ (s.card:ℝ)*(a*δ) := by
  have q : (0:ℝ) < Fintype.card Ω := by positivity
  apply le_of_mul_le_mul_left _ q
  calc
    _ = ∑ _w : Ω, b := by simp
    _ ≤ ∑ w, a * ∑ i ∈ s, f w i := sum_le_sum fun w _ => u w
    _ = a * ∑ i ∈ s, ∑ w, f w i := by rw [← Finset.mul_sum,sum_comm]
    _ ≤ a * ∑ _i ∈ s, (Fintype.card Ω:ℝ)*δ :=
      mul_le_mul_of_nonneg_left (sum_le_sum v) p
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

def SphereAverage (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (a ρ : ℝ)
    (T : Finset (Rot E)) : Prop :=
  T.Nonempty ∧ (∀ U ∈ T, Admissible Q J K U) ∧
    ∀ x ∈ Qᗮ, ∀ y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (∑ U ∈ T, exp (a*⟪x,U y⟫)) ≤
        (T.card:ℝ)*exp (a*ρ + a^2*‖x‖^2/(finrank ℝ Qᗮ:ℝ))

theorem sphere_average (v : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (p : 0 ≤ a) (r : 0 < ρ) :
    ∃ T, SphereAverage Q J K a ρ T := by
  obtain ⟨T,g,q,l⟩ := finite_rotations Q J K a r
  rw [abs_of_nonneg p] at l
  refine ⟨T,g,q,?_⟩
  intro x h y u w
  have d := Q.finrank_add_finrank_orthogonal
  obtain ⟨z,e,j⟩ := sign_space Qᗮ (by omega) x a
  rw [Real.exp_add]
  refine shift_average (fun i U => exp (a*⟪z i,U y⟫)) (exp_pos _).le ?_ ?_
  · intro i
    obtain ⟨V,k,b⟩ := good_transitive v f dim h (e i).1 (e i).2.symm
    simpa only [b] using l V k x y u w
  intro U _
  exact j (U y) (by rwa [U.norm_map])

end Front
end BGT.Gap.Power.Rotations
