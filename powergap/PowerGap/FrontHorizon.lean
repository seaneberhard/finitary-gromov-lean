/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProducts

/-! An explicit length at which both kinds of words fit and every long product has a lift. -/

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


def reach (st : Stage t w G W s₀ B₀ L R δ ρ) (h : ℕ) :=
  reachField (st.frames.track h) (tower t 22830000)

theorem Chosen.long :
    (duration_p t w 18)^4 ≤ reach st h := by
  have z := st.index
  apply reach_lower cut.time.1 (tower_pos _ _)
  · rw [duration_p,Nat.cast_pow,Nat.cast_ofNat]
    exact tower_mono st.powers.1 (by omega)
  · exact le_trans (by norm_num) st.powers.2.2.1
  · exact cut.probe.1.trans st.top

theorem Chosen.long_fit (le : (q:ℝ) ≤ tower t 22830000) :
    (q*reach st h)*2 ≤ 2^(t^27187999) ∧
    ((q*reach st h:ℕ):ℝ)*(4*st.frames.track h)+(tower t 27187999 ^ 100)⁻¹ ≤
      5*(tower t 22830000)⁻¹ := by
  have a := st.powers.1
  have k : ((q*reach st h:ℕ):ℝ)*st.frames.track h*tower t 22830000 ≤ 1 :=
    reach_cost cut.time.1 (tower_pos _ _) le
  obtain ⟨b,d⟩ := long_limits (tower_big a 22830000 (by decide))
    (tower_mono (a:=22830000) (b:=27187998) a (by decide)) (tower_raise (k:=27187998) (j:=27187999) a (by decide) (by omega))
    (st.base.trans cut.time.2.1) k
  refine ⟨?_,d⟩
  unfold tower at b
  exact_mod_cast b


end Front
end BGT.Gap.Power.Rotations
