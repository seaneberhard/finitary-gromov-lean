/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSampleError

/-! A single table controls the compressed variance and the padded energy. -/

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


variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]


def signLoss (a : ℝ) (z : Finset D₀) (y : (Ω → D₀) → E) : ℝ :=
  ∑ s ∈ (univ : Finset Ω).powerset.erase ∅, (2/a)^s.card *
    purity (splitSet s D₀) (screened z s y)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] [Nonempty D₀] in
theorem sign_list {a : ℝ} {y : (Ω → D₀) → E} (tag : GoodTag z₀ f)
    (en : ∑ i, ‖x i‖^2 ≤ 1) (p : 0 < a)
    (fee : 4*Fintype.card Ω ≤ Fintype.card M₀)
    (low : signLoss (Fintype.card M₀) z₀ y ≤ a/2) :
    ∃ u : Ω → Table M₀ D₀,
      ‖sampled (taggedRows f u) y - raw y‖^2 ≤ a ∧
      padEnergy (taggedRows f u) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool)) := by
  have size : 4*Fintype.card Ω ≤ Fintype.card (M₀ × (WalshBits D₀ → Bool)) := by
    rw [Fintype.card_prod]
    exact fee.trans (Nat.le_mul_of_pos_right _ (Fintype.card_pos))
  have fit : (Fintype.card Ω:ℝ)*(2 / Fintype.card (M₀ × (WalshBits D₀ → Bool))) ≤ 1/2 := by
    have e : (↑(4*Fintype.card Ω:ℕ):ℝ) ≤ Fintype.card (M₀ × (WalshBits D₀ → Bool)) :=
      Nat.cast_le.mpr size
    push_cast at e
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [e]
  have w := (screened_variance M₀ tag y).trans low
  have b := walsh_pad_bound M₀ tag en fit
  obtain ⟨u,r,s⟩ := joint_budget _ _ (half_pos p) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg (taggedRows f u) x) w b
  exact ⟨u,r.trans_eq (mul_div_cancel₀ _ (by norm_num)),s.trans_eq (by ring)⟩

end Front
end BGT.Gap.Power.Rotations
