/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCoordinates

/-! A residual of norm at least two thirds remains spread after a small correction. -/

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


omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem spread_after (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (mass : 2/3 ≤ ‖T₀‖) (flat : (r:ℝ)*‖marginal T₀‖ ≤ 1/8)
    (err : ‖T₀-Y₀‖ ≤ 1/8) :
    Spread r (mat (raw (readRows c₀ Y₀))) := by
  let x := readRows c₀ T₀
  let y := readRows c₀ Y₀
  have a : (r:ℝ)*‖mat (raw x)‖ ≤ 1/8 := by unfold x; rwa [read_cov]
  have e : ∑ l, ‖x l-y l‖^2 ≤ 1/64 := by
    have f := pow_le_pow_left₀ (norm_nonneg _) err 2
    rw [pair_norm c₀] at f
    simp only [map_sub,sub_apply] at f
    exact f.trans (by norm_num)
  have m : 4/9 ≤ ∑ l, ‖x l‖^2 := by
    rw [show x = readRows c₀ T₀ from rfl,read_energy]
    exact (by norm_num : (4:ℝ)/9 ≤ (2/3:ℝ)^2).trans
      (pow_le_pow_left₀ (by norm_num) mass _)
  intro f v h
  have l := (trace_little f v x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans a)
  have b := raw_total x f
  rw [← sum_add_sum_compl v] at b
  change 1/8 ≤ ∑ l ∈ vᶜ, ⟪mat (raw y) (f l),f l⟫
  linarith only [l,b,m,e,trace_shift f vᶜ x y]


end Front
end BGT.Gap.Power.Rotations
