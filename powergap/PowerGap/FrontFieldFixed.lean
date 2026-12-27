/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCapture

/-! The scalar block inherits rigidity for all relatives. A common fixed plane gives the word test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut


variable [DecidableEq (Rot E')] {P : Submodule ℝ E'}

theorem Chosen.rigid (u : Shrink v₁ v₂ (2^(t^81122800))) :
    Rigid (relatives v₂ D₁) (fun U => op U) (t^53935000) (ρ-4*st.frames.track h) := by
  obtain ⟨b,hb⟩ := u.2.1
  exact fun P test => (cut.cells_all u b hb).1 P (fun _ hi => test _ (rel_pair hb hi))

theorem Chosen.quiet (u : Shrink v₁ v₂ (2^(t^81122800))) (rank : finrank ℝ P ≤ t^53999000)
    (a : Fixed (relatives v₂ D₁) id P.starProjection (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
        ∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖ := by
  obtain ⟨b,hb⟩ := u.2.1
  have z : Preserves v₂ D₁ (D₁ b) Pᗮ (st.frames.test h) := by
    apply preserves_of_commutes
    intro i hi
    rw [opposite,norm_sub_rev]
    have m := a _ (rel_pair hb hi)
    unfold commError at m
    rw [id_eq,map_mul] at m
    exact m
  have v := cut.family u (by rw [orthogonal_orthogonal]; exact rank) z
  rw [orthogonal_orthogonal] at v
  exact v


end Front
end BGT.Gap.Power.Rotations
