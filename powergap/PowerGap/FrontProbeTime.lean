/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProbeFit

/-! Account for both occurrences of each word in a test of a conjugated difference. -/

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


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probes_short (large : tower t 22830000 ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹) :
    (↑(p^4:ℕ):ℝ)*δ ≤ (tower t 22830000)⁻¹ := by
  have a := (tower_one _ _).trans large
  have b := (tower_pos _ _).trans_le large
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left small (by positivity)).trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ (p:ℝ)^4)).trans
    ((pow_succ _ _).symm.le.trans (pow_le_pow_right₀ a (by decide)))

variable [DecidableEq Ω]

theorem Turning.tracks (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (large : tower t 22830000 ≤ (p:ℝ)) (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (test : ∀ U ∈ D, TracksTest b₀ x U δ) (w : Z ∈ D^q) (l : X ∈ R) (r : Y ∈ R) :
    TracksTest b₀ x ((X*Z)⁻¹*(Y*Z)) ((tower (t^20) 758433)⁻¹) := by
  have v := test_power test w
  have s := probes_short large small
  have a := (test_power test (h.inWords l)).product v
  have b := (test_power test (h.inWords r)).product v
  intro u hu
  refine (a.inverse.product b u hu).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ (probe_margin big).1) (by positivity))
  linarith only [s,h.budget,tower_pos t 22830000,inv_pos.mpr (tower_pos t 22830000)]

end Front
end BGT.Gap.Power.Rotations
