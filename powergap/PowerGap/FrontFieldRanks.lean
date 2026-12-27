/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldFixed

/-! Dimension and tolerance reserves on every scalar block. -/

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


theorem Chosen.limits :
    5*t^53935000 ≤ finrank ℝ E' ∧ (finrank ℝ E':ℝ) ≤ tower t 22830000 ∧
    st.frames.test h ≤ ρ-4*st.frames.track h := by
  obtain ⟨low,up,_⟩ := cut.size
  have a := st.big
  have b := st.powers.2.1
  refine ⟨?_,(Nat.cast_le.mpr up).trans st.powers.2.2.2.1,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by decide)).trans low.le))
  · linarith only [cut.time.2.2,cut.time.1,st.frames.ep _ cut.stage]

theorem Chosen.reserve (small : k ≤ t) :
    st.frames.track h*(tower t 22830000)^k ≤ st.frames.test h :=
  mul_le_mul_of_nonneg_left (tower_raise st.powers.1 (by decide) small) cut.time.1.le

theorem Chosen.limit (small : k+30 ≤ t) :
    (tower t 22830000)^30*(st.frames.track h*(tower t 22830000)^k) ≤
      st.frames.track h*(tower t 22830000)^(k+30) ∧
    st.frames.track h*(tower t 22830000)^(k+30) ≤ st.frames.test h := by
  refine ⟨?_,cut.reserve small⟩
  rw [pow_add]
  exact le_of_eq (by ring)


end Front
end BGT.Gap.Power.Rotations
