/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakProjection

/-! Operator displacement is controlled by normalized energy, without an invariant splitting. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


def EnergyBound (X : Rot E) (ε : ℝ) :=
  dR E*‖offset X‖^2 ≤ 4*‖vec (offset X)‖^2+dR E*ε

theorem NormalWord.spread (u : NormalWord A₁ T n X)
    (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (q : ∀ Z ∈ T, ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖)
    (p : 0 ≤ b) (c : 0 ≤ a) (l : 0 ≤ ρ) (sq₀ : 16*a ≤ ρ^2)
    (g : ∀ V ∈ A₁, GoodColumns J K Q (op (V⁻¹*X*V)) a ∧
      GoodColumns J K Q (adjoint (op (V⁻¹*X*V))) a)
    (margin : 32*a ≤ ε) (cost : (n:ℝ)*(b*2+2*ρ) ≤ ε) :
    EnergyBound X ε := by
  unfold EnergyBound
  rcases le_or_gt (dR E*‖offset X‖^2) (4*‖vec (offset X)‖^2+32*dR E*a) with h|h
  · linarith only [h,mul_le_mul_of_nonneg_left margin (dR_nonneg E)]
  obtain ⟨v,e⟩ := peak_motion X (by omega)
  have w (V : Rot E) (i : V ∈ A₁) : ‖Qᗮ.starProjection (V.symm (‖offset X‖ • v))‖ ≤ ρ := by
    have b := (e.back V).project s f dim half c (g V i).1 (g V i).2
      (by rwa [offset_hs,shifted_size])
    rw [shifted_size] at b
    rw [map_smul]
    exact le_of_sq_le_sq (b.trans sq₀) l
  have r := u.action q p w
  change ‖offset X (‖offset X‖ • v)‖ ≤ _ at r
  rw [map_smul,norm_smul,norm_smul,e.1,mul_one,e.attain,
    Real.norm_of_nonneg (norm_nonneg _),← sq] at r
  have t := r.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (offset_two X) p) le_rfl) (by positivity)).trans cost)
  exact (mul_le_mul_of_nonneg_left t (dR_nonneg _)).trans (le_add_of_nonneg_left (by positivity))

end Front
end BGT.Gap.Power.Rotations
