/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTolerances

/-! The scalar selection applies with unchanged rank and cardinal tests on the original labels. -/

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

variable (st : Stage t w G W s₀ B₀ L R δ ρ)
include st

theorem Stage.money :
    3*t^53935000 ≤ finrank ℝ E ∧ 3*t^81122800 ≤ t^53935000*t^27187900 ∧
    3*t^53935000 + t^53999000 ≤ t^54000000 := by
  have big := st.big
  have tp : 0 < t := by omega
  have a : 3*t^53935000 ≤ t^53999000 :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))
  have b : 3*t^53935000+t^53999000 ≤ t^54000000 :=
    (Nat.add_le_add_right a _).trans (power_add (by omega) (by decide) (by decide))
  refine ⟨(Nat.le_add_right _ _).trans (b.trans st.large.le),?_,b⟩
  rw [← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem Stage.stable : NoSplitAfter s₀ B₀ (t^53935000) (3*t^81122800) (-1) ρ :=
  st.test.1.stable st.labels st.money.2.1

theorem Stage.scalar :
    HasScalarBlock s₀ B₀ (t^81122800) (-1) st.frames :=
  scalar_block st.stable st.money.1 st.frames

theorem Stage.margin (low : h ≤ 2) :
    δ ≤ st.frames.track h ∧
    20*(tower t 22840000)^6*st.frames.track h ≤ ρ := by
  exact ⟨le_mul_of_one_le_right st.room.1.le (one_le_pow₀ (one_le_pow₀ (tower_one _ _))),
    (stepError_hold (le_trans (by norm_num) st.powers.2.2.2.2) st.room.1.le
      st.room.2.1 low).2⟩


end Front
end BGT.Gap.Power.Rotations
