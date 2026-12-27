/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRemoveRepeat

/-! The selected projection can be used for all the bounded-order removal steps. -/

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


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}


theorem Selected.capture_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    pairScale t*rankTime t k η i /4 ≤ rankStep t*rankTime t k η i ∧
    rankStep t*rankTime t k η i ≤ η*tower t 22840000 := by
  have m := z.big
  obtain ⟨l,_,e,g⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have x : pairScale t ≤ rankStep t :=
    tower_mono (by omega) (by decide)
  have a := (pair_room z.big).1
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right x l,mul_le_mul_of_nonneg_right a l,l],
    (wide_budget z.big l).1.trans (e.trans g)⟩

variable [Finite I]

theorem Selected.low_removal (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t
      (pairScale t*rankTime t k η i/4) (localError t) := by
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 13350000))
  have pay := d.capture_price z (by omega)
  intro T ε en mov ep cost
  refine z.one_removal (d.keep z.room.1 le_rfl d.same) o (d.stable_inserts z b₀ c₀) ?_
    ext.cap (by unfold localError rankStep;have := tower_pos t 100000;positivity) pay.1 pay.2 en mov ep cost
  intro X n f a m
  exact d.low_residual z stop ext fix al ord n f a m (by linarith)


end Front
end BGT.Gap.Power.Rotations
