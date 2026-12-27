/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandOperator
public import PowerGap.FrontSieveBlockAscent

/-! Real coordinates for the block counting theorem. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix


def chart (e : OrthonormalBasis ι ℝ E) (v : E) (i : ι) := ⟪e i,v⟫

def rowMatrix (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) : Matrix ι ι ℝ :=
  fun i j => ⟪e i,M (e j)⟫

omit [FiniteDimensional ℝ E] in
theorem chart_sub (e : OrthonormalBasis ι ℝ E) (x y : E) :
    chart e x - chart e y = chart e (x-y) := by
  ext i
  exact (inner_sub_right _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem mag_chart (e : OrthonormalBasis ι ℝ E) (v : E) :
    mag (chart e v) = ‖v‖ := by
  apply (sq_eq_sq₀ (mag_nn _) (norm_nonneg _)).mp
  rw [mag_sq,dotProduct,← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  rw [chart,real_inner_comm v]

omit [FiniteDimensional ℝ E] in
theorem chart_surj (e : OrthonormalBasis ι ℝ E) (u : ι → ℝ) :
    ∃ v : E, chart e v = u := by
  classical
  refine ⟨∑ i, u i • e i,?_⟩
  ext i
  simp [chart,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal]

omit [FiniteDimensional ℝ E] in
theorem row_action (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) (v : E) :
    rowMatrix e M *ᵥ chart e v = chart e (M v) := by
  ext i
  change (∑ j, ⟪e i,M (e j)⟫ * ⟪e j,v⟫) = ⟪e i,M v⟫
  conv => rhs; rw [← e.sum_repr' v,map_sum,inner_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,real_inner_smul_right,mul_comm]

end Front
end BGT.Gap.Power.Rotations
