/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRemovePrice

/-! A bounded-order tensor is approximated after projection by an element of the insertion subspace. -/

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


variable [Finite I]

theorem Selected.low_fit (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (en : ‖T₀‖ ≤ 1)
    (move : InPlace b₀ c₀ u B T₀ (tower t 20 * rankTime t k η i)) :
    ∃ H ∈ inserts b₀ c₀ J K, ‖firstOp Cᗮ.starProjection (T₀-H)‖^2 ≤ (tower t 10)⁻¹ := by
  have h := d.low_removal z stop ext fix al ord c₀
  have e := (d.time_cost z (by omega)).1
  have g := z.big
  have a : 6000001 ≤ t := by omega
  obtain ⟨p,q⟩ := repeat_small z.big
  obtain ⟨H,hH,_,_,w⟩ := h.repeat a p en move (mul_nonneg (tower_pos _ _).le e) _
    (repeat_fit z.big e)
  refine ⟨H,hH,(pow_le_pow_left₀ (norm_nonneg _) (w.trans q) 2).trans ?_⟩
  have m : 4 ≤ tower t 10 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  have y := tower_pos t 10
  rw [mul_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) y]
  nlinarith only [mul_le_mul_of_nonneg_right m y.le]


end Front
end BGT.Gap.Power.Rotations
