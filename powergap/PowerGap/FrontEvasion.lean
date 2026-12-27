/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNested

/-! Quiet words for every admissible approximate projection of the tracked family. -/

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
variable [FiniteDimensional ℝ F] {t : Finset I} {r y : ℕ} {b : I}

variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}

variable [Finite I] [DecidableEq (Rot E)] [DecidableEq (Rot F)]

theorem Force.constrained (h : Force s A q r y p ρ) (sub : Shrink s t (2^(r*y)))
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r ≤ finrank ℝ F) (small : finrank ℝ F ≤ finrank ℝ P + q)
    (a : Tracks t A B L R δ) (d : 0 ≤ δ)
    (b : Preserves t B Z P η) (e : 0 ≤ η) (fit : 8*(δ+2*η) ≤ ρ) :
    ∃ T ⊆ (relatives t B)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ F*y) < T.card ∧ ∀ X ∈ T,
        (∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
        ∃ U ∈ (relatives t A)^(p^4), Shadows L U X ((p:ℝ)^4*(2*δ)) ∧
          Quiet (L.comp P.subtypeₗᵢ).toLinearMap.range U (((p:ℝ)^7)⁻¹) := by
  have low := (quiet_scale big tiny).1
  obtain ⟨D,z⟩ := b.letters e (by linarith)
  obtain ⟨W,u,v,n,w⟩ := h.tracked sub big tiny cost small
    (a.restrict_block Subset.rfl z le_rfl) (by positivity) fit
  obtain ⟨apart,room⟩ := inner_scale big tiny (show δ ≤ ρ by linarith)
  obtain ⟨T,x,j,c,y⟩ := track_packed a d u v (nested L P) w (by positivity)
    (by norm_num : (0:ℝ) ≤ 1/20000) (by rw [Nat.cast_pow]; exact apart)
  refine ⟨T,x,j,n.trans_eq c.symm,?_⟩
  intro X hx
  obtain ⟨U,m,g,k⟩ := y _ hx
  rw [Nat.cast_pow] at g
  refine ⟨?_,U,u m,g,k⟩
  exact fun _ hv => (inner_displacement g k hv).trans
    (mul_le_mul_of_nonneg_right room (norm_nonneg _))


end Front
end BGT.Gap.Power.Rotations
