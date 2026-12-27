/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldRoom

/-! The actual scalar-linear relative words on every large remaining set of labels. A projection may be chosen after restricting the labels. -/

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

variable [DecidableEq (Rot E')] [DecidableEq (Rot E)] {P : Submodule ℝ E'} {Z' : Rot E'}

theorem Chosen.constrained (u : Shrink v₁ v₂ (2^(t^81122800)))
    (rank : finrank ℝ Pᗮ ≤ t^53999000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E*t^27187900) < T.card ∧ ∀ X ∈ T,
        (∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
        ∃ U ∈ (relatives v₂ B₀)^(p^4), Shadows M U X ((p:ℝ)^4*(2*st.frames.track h)) ∧
          Quiet (M.comp P.subtypeₗᵢ).toLinearMap.range U (((p:ℝ)^7)⁻¹) := by
  exact st.test.constrained (cut.cost u) st.powers.2.2.1 st.top
    ((Nat.mul_le_mul_right _ (by decide : 2 ≤ (3:ℕ))).trans st.money.1)
    (cut.capacity rank) (fun _ hi => cut.track _ (u.1 hi)) cut.time.1.le
    b (st.frames.ep _ cut.stage) cut.time.2.2

omit [DecidableEq (Rot E)] in
theorem Chosen.family (u : Shrink v₁ v₂ (2^(t^81122800)))
    (rank : finrank ℝ Pᗮ ≤ t^53999000) (b : Preserves v₂ D₁ Z' P (st.frames.test h)) :
    let p := duration_p t w 18
    ∃ T ⊆ (relatives v₂ D₁)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
        ∀ X ∈ T, ∀ v ∈ Pᗮ, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖ := by
  classical
  obtain ⟨T,s,e,c,g⟩ := cut.constrained u rank b
  exact ⟨T,s,e,(Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ cut.size.2.1)).trans_lt c,
    fun _ x => (g _ x).1⟩


end Front
end BGT.Gap.Power.Rotations
