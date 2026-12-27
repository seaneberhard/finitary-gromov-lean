/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProbeFactor

/-! A single successful inexpensive sample is incompatible with the separated words. -/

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


theorem Turning.no_sample (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (dim : finrank ℝ E ≤ t^58260000) (large : tower t 22830000 ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (ord : Fintype.card Ω ≤ t^13350000) (sz : Fintype.card M₀ ≤ t^27187000)
    (fee : Fintype.card Ω * Fintype.card M₀ ≤ t^27187000)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (test : ∀ U ∈ D, TracksTest b₀ x U δ)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ¬ Visible t (mat (sampled (taggedRows f u₀) x)) := by
  intro v
  obtain ⟨H,r,pre⟩ := v.image
  have m : (t:ℝ) ≤ p :=
    (strong_dim (t:=t) (by omega) (Nat.le_self_pow (by decide) t) 22830000 (by decide)).trans large
  rw [← Fintype.card_prod] at fee
  refine h.no_records big dim m r (probe_fee big fee _) ?_
  intro W w r₀ _ ne
  obtain ⟨s,k,rec⟩ := h.probe_cell big rk fix b₀ tag bad u₀ w ne
  refine ⟨s,k,fun a ha c hc => probe_factor big pre ?_⟩
  have tr := h.tracks big large small test w c.property a.property
  have near := probe_output big dim ord sz tr (rec _ hc _ ha) energy
  rw [← op_left (c.val*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,
    inv_mul_cancel,map_one,sub_mul,one_mul]
  exact near

end Front
end BGT.Gap.Power.Rotations
