/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnNet

/-! A uniformly separated return cluster embeds at constant resolution in the complex disc. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]


theorem return_metric [Nontrivial E] (s : ScalarList J K)
    (h : 1-bias J X ≤ 1/10^28) (k : 1-bias J Y ≤ 1/10^28) :
    separation X Y ≤ 2/10^12+‖rotTrace J X-rotTrace J Y‖ := by
  have d (V : Rot E) (b : 1-bias J V ≤ 1/10^28) :
      ‖point V-frame (scaleMatrix J (rotTrace J V))‖ ≤ 1/10^12 := by
    change ‖frame (op V)-_‖ ≤ _
    rw [← frame_sub]
    apply le_of_sq_le_sq _ (by norm_num)
    change ‖frame (deviation J V)‖^2 ≤ _
    rw [deviation_square s]
    nlinarith only [b,sq_nonneg (bias J V-1)]
  let w (U : Rot E) := frame (scaleMatrix J (rotTrace J U))
  have c : ‖w X-w Y‖ ≤ ‖rotTrace J X-rotTrace J Y‖ := by
    unfold w
    rw [← frame_sub]
    exact (frame_small _).trans (scale_difference (scalar_cases s).1 _ _)
  have a := norm_sub_le_norm_sub_add_norm_sub (point X) (w X) (point Y)
  have b := norm_sub_le_norm_sub_add_norm_sub (w X) (w Y) (point Y)
  rw [norm_sub_rev (w Y)] at b
  change ‖point X-point Y‖ ≤ _
  linarith only [a,b,c,d _ h,d _ k]

theorem return_cap [Nontrivial E] (s : ScalarList J K) (sep : HSSeparated D (1/10^11))
    (h : ∀ X ∈ D, 1-bias J (Z⁻¹*X) ≤ 1/10^28) : D.card ≤ 2^84 := by
  let u (X : Rot E) := rotTrace J (Z⁻¹*X)
  have a (X : Rot E) (_ : X ∈ D) : ‖u X‖ ≤ 1 := rotTrace_bound s _
  have b (X : Rot E) (x : X ∈ D) (Y : Rot E) (y : Y ∈ D) (n : X ≠ Y) :
      1/10^12+1/10^12 ≤ ‖u X-u Y‖ := by
    have v := return_metric s (h X x) (h Y y)
    rw [separation_left] at v
    have l : 1/10^11 < separation X Y := sep _ x _ y n
    unfold u
    linarith only [v,l]
  have g := ball_count D u (l:=42) (by norm_num : (0:ℝ) < 1/10^12) (by norm_num) a b
  rw [Complex.finrank_real_complex] at g
  exact g

end Front
end BGT.Gap.Power.Rotations
