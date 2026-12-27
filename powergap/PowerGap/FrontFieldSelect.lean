/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldData

/-! Passing to the residual scalar problem, including every quantitative requirement. -/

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


variable [FiniteDimensional ℝ F] [DecidableEq (Rot E')]

theorem Chosen.residual :
    FieldData t (duration_p t w 18) v₁ D₁ J₁ K₁ (st.frames.track h) := by
  have a := st.index
  have f := cut.limits.2.2
  refine ⟨st.big,cut.size.1,cut.size.2.1.trans st.dim,?_,st.base.trans cut.time.2.1,
    ?_,cut.remain.2.1,cut.units,cut.left,cut.right,?_,?_,?_,?_⟩
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact f.trans ((sub_le_self ρ (by have := cut.time.1; positivity)).trans st.top)
  · intro u hu P fixed
    exact cut.rigid hu P (fun _ hi => (fixed _ hi).trans f)
  · exact fun _ hu b hb => (cut.cells_all hu b hb).2
  · exact fun _ hu _ small => cut.simultaneous hu small
  exact cut.fine Subset.rfl (by rw [Nat.cast_pow,Nat.cast_ofNat,tower])


end Front
end BGT.Gap.Power.Rotations
