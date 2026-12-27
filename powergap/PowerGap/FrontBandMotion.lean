/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRealRows

/-! Real block action compatible with the finite ascent theorem. -/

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


omit [FiniteDimensional ℝ E] in
theorem row_mul (e : OrthonormalBasis ι ℝ E) (M N : E →L[ℝ] E) :
    rowMatrix e (M*N) = rowMatrix e M * rowMatrix e N := by
  ext i j
  exact (congrFun (row_action e M (N (e j))) i).symm

omit [FiniteDimensional ℝ E] in
theorem row_one [DecidableEq ι] (e : OrthonormalBasis ι ℝ E) : rowMatrix e 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact (orthonormal_iff_ite.mp e.orthonormal) _ _

theorem row_reverse (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) :
    rowMatrix e (adjoint M) = (rowMatrix e M)ᵀ := by
  ext i j
  rw [transpose_apply,rowMatrix,rowMatrix,adjoint_inner_right,real_inner_comm]

def bandMotion [DecidableEq ι] (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    RealBlocks.Motion (BandGroup e π₀) ι where
  act g := rowMatrix e (bandOp e π₀ g)
  mul g h := by rw [band_op_mul,row_mul]
  id := by rw [band_op_one,row_one]
  inv g := by rw [band_op_rev,row_reverse]

theorem chart_axis (e : OrthonormalBasis ι ℝ E) (s : Finset ι) (v : E) :
    On s (chart e v) ↔ v ∈ axis e s := by
  classical
  constructor
  · intro h
    rw [← e.sum_repr' v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (subset_span ⟨(⟨i,hi⟩:s),rfl⟩)
    have z : ⟪e i,v⟫ = 0 := h _ hi
    rw [z,zero_smul];exact zero_mem _
  · intro h i hi
    unfold chart
    have a := inner_starProjection_left_eq_right (axis e s) (e i) v
    rwa [axis_proj,ite_eq_right hi,zero_smul,inner_zero_left,
      starProjection_eq_self_iff.mpr h,eq_comm] at a

end Front
end BGT.Gap.Power.Rotations
