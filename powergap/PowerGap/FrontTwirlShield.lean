/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlSpread

/-! Transferring scalar approximation through the averaged projection. -/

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


omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem comm_shift (k : N*op X = op X*N) :
    commError (M-N) X = commError M X := by
  rw [commError,commError,sub_mul,mul_sub,k,sub_sub_sub_cancel_right]

theorem Shield.scalar (v : Shield (relatives s B) t n (reachField η (tower t 22830000)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1) (ep : 0 ≤ ε)
    (fix : Fixed ((relatives s B)^(heightN t 600000*n*reachField η (tower t 22830000))) id M ε) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*P.starProjection‖ ≤
      2*(2*(dR E*(tower t 22820000)⁻¹+2*ε)+ε) := by
  have h := (pulse_ranks z.big z.high.le m.rank).1
  have k (X : Rot E) := m.admissible_error (X:=X) z.big (rel_one z.ne) u fix
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (height_pos _ _) r))
  have p : 0 ≤ dR E*(tower t 22820000)⁻¹+2*ε := by
    have := tower_pos t 22820000
    unfold dR
    positivity
  obtain ⟨N,l,g,a⟩ := scalar_approx z.units m.field (by omega) u p k
  refine ⟨N,l,g,v.transfer a ?_⟩
  intro X h
  rw [id_eq,comm_shift (l.comm (word_central z.left h) (word_central z.right h))]
  exact fix _ h

end Front
end BGT.Gap.Power.Rotations
