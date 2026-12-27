/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProjectionPath

/-! A deterministic choice of all rotations with telescoping variance cost. -/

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


theorem ProjectionPath.average (u : ProjectionPath D Q n P₀) (h : SphereAverage Q J K a ρ T)
    (p : ∀ i ∈ s, ‖f i‖ ≤ 1) (q : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ U, RotationPath D Q J K n U ∧
      (∑ i ∈ s, w₀ i * exp (a*⟪f i,U (g i)⟫)) ≤
      ∑ i ∈ s, w₀ i * exp (n*(a*ρ) + a*⟪P₀ (f i),g i⟫ +
        a^2/(finrank ℝ Qᗮ:ℝ)*(‖f i‖^2-‖P₀ (f i)‖^2)) := by
  induction u generalizing f w₀ with
  | start =>
    refine ⟨_,.start,?_⟩
    simp only [Nat.cast_zero,zero_mul,zero_add,show ∀ x : E, (1 : E →L[ℝ] E) x = x from fun _ => rfl,
      sub_self,mul_zero,add_zero]
    exact le_rfl
  | @step V n A v u ih =>
    let B := tilted Q V
    let c := a^2/(finrank ℝ Qᗮ:ℝ)
    let b i := a*ρ + c*(‖f i‖^2-‖B (f i)‖^2)
    let wt i := w₀ i*exp (b i)
    have k : ∀ i ∈ s, ‖B (f i)‖ ≤ 1 := fun i m => (tilt_short _ _ _).trans (p i m)
    have l : ∀ i ∈ s, 0 ≤ wt i := fun i m => mul_nonneg (w i m) (exp_pos _).le
    obtain ⟨U,d,e⟩ := ih k l
    have r : ∀ i ∈ s, ‖U (g i)‖ ≤ 1 := fun i m => (U.norm_map _).le.trans (q i m)
    obtain ⟨X,j,t⟩ := h.select V p r w
    refine ⟨_,.step v j d,t.trans (le_trans ?_ (e.trans ?_))⟩
    · apply sum_le_sum
      intro i _
      unfold wt b c B
      rw [mul_assoc,← Real.exp_add]
      apply le_of_eq
      congr 2
      ring
    apply sum_le_sum
    intro i _
    unfold wt b c B
    rw [mul_assoc,← Real.exp_add,show (A*tilted Q V) (f i) = A (tilted Q V (f i)) from rfl,Nat.cast_succ]
    apply le_of_eq
    congr 2
    ring

end Front
end BGT.Gap.Power.Rotations
