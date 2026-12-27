/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSideRank

/-! Choosing a large subspace for the projected energy increment. -/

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


structure Shield (D : Finset (Rot E)) (t n q : ℕ) (Q P : Submodule ℝ E) : Prop where
  rk : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E
  fix : Fixed (D^(heightN t 500000*n*q)) id P.starProjection (tower t 10000)⁻¹
  lift : ∃ μ, Screen Q P μ ∧ LawWords μ D (heightN t 600000*n*q)

theorem FieldDesign.shield (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (n q : ℕ) :
    ∃ P, Shield (relatives s B) t n q Q P := by
  obtain ⟨μ,supp,u⟩ := side_law z.big z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 500000) (by decide : 500000 < 600000)
  have ep : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have fix := tilted_fix Q u ep ep
  obtain ⟨fit,room⟩ := side_price z.big z.dim
  obtain ⟨P,w,f⟩ := screen_exists μ Q (inv_pos.mpr (tower_pos t 20000)) fit
    (ε:=8*sideErr t) (D:=(relatives s B)^(heightN t 500000*n*q))
    (fun _ h => (fix _ h).trans (side_accuracy z.big)) room
  exact ⟨P,w.rank z.big z.high m.rank,f,μ,w,supp⟩

theorem Shield.trace (v : Shield D t n q Q P) :
    (dR E-realTr P.starProjection)*(t:ℝ)^50000 ≤ dR E :=
  screen_trace v.rk

theorem Shield.transfer (v : Shield D t n q Q P) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : Fixed (D^(heightN t 600000*n*q)) id M b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  obtain ⟨μ,scr,supp⟩ := v.lift
  exact scr.transfer x fun _ hi => y _ (supp _ hi)

end Front
end BGT.Gap.Power.Rotations
