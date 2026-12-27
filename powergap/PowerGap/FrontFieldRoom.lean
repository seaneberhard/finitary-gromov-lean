/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontChosen

/-! Quantitative room for an additional projection and a simultaneous displacement test. -/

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

omit cut [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [DecidableEq (Rot F)] in
theorem field_slack (p : 80000 ≤ α) (d : 0 ≤ δ) (e : η ≤ δ*α)
    (bound : 20*α^6*δ ≤ ρ) : 8*(δ+2*η) ≤ ρ := by
  have le : 1 ≤ α := by linarith
  have k : 2*α ≤ α^6 := (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ α)
    (by linarith : 0 ≤ α)).trans ((sq α).symm.le.trans (pow_le_pow_right₀ le (by decide)))
  have v : 8*(1+2*α) ≤ 20*α^6 := by linarith only [p,k]
  linarith only [mul_le_mul_of_nonneg_right v d,e,bound]

theorem Chosen.time :
    0 < st.frames.track h ∧ δ ≤ st.frames.track h ∧
      8*(st.frames.track h+2*st.frames.test h) ≤ ρ := by
  obtain ⟨k,u⟩ := st.margin cut.stage
  have p := st.room.1.trans_le k
  exact ⟨p,k,field_slack st.powers.2.2.2.2 p.le le_rfl u⟩

theorem Chosen.capacity {P : Submodule ℝ E'} (rank : finrank ℝ Pᗮ ≤ t^53999000) :
    finrank ℝ E ≤ finrank ℝ P + t^54000000 := by
  have high := st.money.2.2
  have cap := cut.size.2.2
  have dim := P.finrank_add_finrank_orthogonal
  omega


end Front
end BGT.Gap.Power.Rotations
