/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSimultaneous

/-! Uniform displacement bound for the common family. -/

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


theorem Chosen.probe :
    st.frames.track h ≤ ρ ∧
    ((duration_p t w 18:ℝ)^6)⁻¹ + 2*((tower t 22830000)⁻¹+(tower t 22830000)⁻¹)
      ≤ 5*(tower t 22830000)⁻¹ := by
  have z := st.index
  have low : tower t 22830000 ≤ (duration_p t w 18:ℝ) := by
    rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  have a : 1 ≤ (duration_p t w 18:ℝ) := (tower_one _ _).trans low
  have b := le_self_pow₀ a (by decide : 6 ≠ (0:ℕ))
  have c := one_div_le_one_div_of_le (tower_pos _ _) (low.trans b)
  rw [one_div,one_div] at c
  exact ⟨by linarith only [cut.time.1,cut.limits.2.2,st.frames.ep _ cut.stage],
    by linarith only [c]⟩


end Front
end BGT.Gap.Power.Rotations
