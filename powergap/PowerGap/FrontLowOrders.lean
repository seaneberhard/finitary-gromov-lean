/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignBudget

/-! Low-order variance must be visible on a pair or on a triple. -/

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


theorem FieldData.low_orders (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^81122800))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^100000)
    (rk : finrank ℝ P ≤ t^53935000)
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^53935000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η k))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η k)) :
    (∃ o : Finset Ω, o.card = 1 ∧ invPower t 31499699 <
      purity (splitSet o D₀) (screened z₀ o (Pᗮ.starProjection ∘ x))) ∨
    (∃ o : Finset Ω, o.card = 2 ∧ invPower t 4600000 <
      purity (splitSet o D₀) (screened z₀ o (Pᗮ.starProjection ∘ x))) := by
  by_contra! h
  have g := z.big
  have tp : 6000001 ≤ t := by omega
  have hp : 0 < t := by omega
  obtain ⟨pad,fee,e⟩ := few_probes z.big ord
  have hi := z.sign_criterion keep stop (ord.trans (Nat.pow_le_pow_right hp (by decide)))
    (pow_pos hp _) (Nat.pow_le_pow_right hp (by decide)) fee pad rk fix al en spread first test
  have fit := e.trans ((invPower_tiny tp (by decide : 1 ≤ 26960000)).trans
    (by norm_num : (1:ℝ)/6000001 ≤ 1/2))
  have py := power_pos tp 27080000
  have en' : ∑ i, ‖(Pᗮ.starProjection ∘ x) i‖^2 ≤ 1 :=
    (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Pᗮ.norm_starProjection_apply_le (x i)) 2).trans en
  have u := sign_sum en' py.le (invPower_pos tp 31499699).le (invPower_pos tp 4600000).le
    fit h.1 h.2
  exact hi.not_ge ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
    (few_budget g z.dim (by positivity) e))

end Front
end BGT.Gap.Power.Rotations
