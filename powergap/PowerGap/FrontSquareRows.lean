/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBaseLaw

/-! The two short loop equations for one relative draw. -/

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


open scoped commutatorElement

theorem read_short {A B : MomentGrid} (h : Meets (u^1) (2*(power u 2)⁻¹) A B)
    (a : Adjusted t n u) : Meets 2 (1/10^40) A B := by
  have k : 2 ≤ u^1 := by rw [pow_one]; have := a.huge; omega
  intro m ml
  exact (sum_le_sum_of_subset_of_nonneg (range_mono k) (fun _ _ _ => norm_nonneg _)).trans
    ((h m (ml.trans k)).trans (mul_le_mul_of_nonneg_right a.tight (by positivity)))

theorem square_rows [Nontrivial E] (s : ScalarList J K) (a : Adjusted t n u)
    (x : Commute J (op X)) (v : Commute J (op Y))
    (p : scaledErrors u 1 2 (units4 J K) (op X) (adjoint (op X)) Y ≤ 1) :
    SquaresBias 2 (1/10^40) J X ⁅X,Y⁆ := by
  obtain ⟨l,r⟩ := read_errors a.huge p
  have j := (field_skew s).1
  have z := commute_adj x j
  exact commutator_step s v le_rfl (by norm_num)
    (read_short (l.meets s x (commute_spun v j z)) a)
    (read_short (reversed_equations s x z v r) a)

end Front
end BGT.Gap.Power.Rotations
