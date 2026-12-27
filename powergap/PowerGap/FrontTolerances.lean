/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCounting

/-! Scalar test thresholds well inside the interval of the selected block. -/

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

theorem Stage.powers :
    6000001 ≤ t ∧ 0 < t ∧ 80000 ≤ (duration_p t w 18:ℝ) ∧
    (finrank ℝ E:ℝ) ≤ tower t 22830000 ∧
    80000 ≤ tower t 22840000 := by
  have big := st.big
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have index := st.index
  refine ⟨h,tp,?_,?_,tower_big h _ (by decide)⟩
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_big h _ (by omega)
  have e : t^58260000 ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold tower
  exact_mod_cast st.dim.trans (e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (22830000:ℕ)))))

theorem Stage.room :
    0 < δ ∧ δ*(tower t 22840000)^24 ≤ ρ ∧ ρ ≤ 1 := by
  obtain ⟨big,_,p,_,_⟩ := st.powers
  have d := lt_of_lt_of_le (inv_pos.mpr (tower_pos _ _)) st.base
  refine ⟨d,?_,(quiet_scale p st.top).1.le⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (tower_raise big (by decide) (by omega)) d.le).trans st.ratio

def Stage.frames : Stages (finrank ℝ E) (t^53935000) ρ :=
  scaleStages (pow_pos st.powers.2.1 _) (tower_one t 22830000) st.powers.2.2.2.1
    (le_trans (by norm_num) st.powers.2.2.2.2)
    (tower_raise st.powers.1 (by decide) (by have := st.big; omega)) st.room.1.le
    st.room.2.1 st.room.2.2


end Front
end BGT.Gap.Power.Rotations
