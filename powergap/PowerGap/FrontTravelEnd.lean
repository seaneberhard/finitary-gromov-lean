/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTiltWindow

/-! The comparison estimate at the final word lengths. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}


theorem FieldDesign.weighted (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (l : TravelLaw μ D Q J K (t^10) (tower t 22713000)⁻¹)
    (input : ThinInput t D Q M)
    (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4)
    (v : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S))
    (small : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ‖cross M r.2 s.2‖ ≤ 1/100 →
      W r.2 s.2 ≤ (tower t 22712000)⁻¹) :
    twoDraw μ W ≤ 5*(tower t 22712000)⁻¹ := by
  obtain ⟨n,le,P,path,res⟩ := tilt_window z.big z.dim D Q
  obtain ⟨e₁,e₂,e₃,d,o⟩ := weight_price z.big z.dim
  have h := (pulse_ranks z.big z.high.le m.rank).1
  have r : dR E ≤ 2*dR Qᗮ := by
    have g := Q.finrank_add_finrank_orthogonal
    unfold dR
    exact_mod_cast (by omega : finrank ℝ E ≤ 2*finrank ℝ Qᗮ)
  exact draw_absorb path z.units m.field (by omega) r input.1 input.2.1
    (input.2.2 P path.contract res) l w b v d o
    (travel_margin z.big le e₁) (travel_margin z.big le e₂)
    (tail_margin z.big z.high e₃) (inv_nonneg.mpr (tower_pos _ _).le) small

end Front
end BGT.Gap.Power.Rotations
