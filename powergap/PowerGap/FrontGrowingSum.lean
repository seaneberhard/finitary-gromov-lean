/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGrowingCost

/-! From tested covariances to the sign bound at the full order. -/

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


variable {z₁ : Finset D₀}

theorem FieldData.growing_sum (z : FieldData t p s B J K η)
    (pc : forbidden J K P = P) (cc : forbidden J K C = C)
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (rank : finrank ℝ (extra P C) ≤ t^31500000)
    (ord : Fintype.card Ω ≤ t^13350000)
    (en : ∑ j, ‖x j‖^2 ≤ 1) (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (test : Tested b₀ J K z₀ (t^4) (tower t 10)⁻¹ (scalars b₀ x)) :
    (finrank ℝ E:ℝ)*signLoss (power t 13700000) z₀ (Cᗮ.starProjection ∘ x) ≤
      invPower t 517 := by
  have pos := (Nat.zero_le _).trans_lt z.high
  have size : Fintype.card (Option Ω) ≤ t^13350001 := by
    rw [Fintype.card_option]
    exact (growing_probes z.big ord).2.2
  have count := (aligned_extra_count al g).trans rank
  have fee := supported_fee (C := C) (P := P) (z₀ := z₀) (z₁ := z₁) z.units pos
    (by rwa [cc]) (by rwa [pc]) (by rwa [pc]) (scalar_harmonic b₀ x harm)
  obtain ⟨p,b,y⟩ := growing_rate z.big
  obtain ⟨l,c,w⟩ := growing_price z.big z.high.le size count p b
  obtain ⟨low,small⟩ := growing_dust z.big z.dim
  have norm : energy (scalars b₀ x) ≤ 1 := by rwa [scalar_energy]
  have v := close_with_fee z.units pos test norm low w fee l small (growing_tail z.big z.dim p c)
  exact (mul_le_mul_of_nonneg_left (option_sum b₀ x p al) (Nat.cast_nonneg _)).trans (v.trans y)

end Front
end BGT.Gap.Power.Rotations
