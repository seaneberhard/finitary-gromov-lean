/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandSpace

/-! The orthogonal direct sum of the individual band actions. -/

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


def bandOp (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (g : BandGroup e π₀) : E →L[ℝ] E :=
  ∑ b ∈ bandIds π₀, liftOp (axis e (bandSet π₀ b)).subtypeₗᵢ (op (g b))

theorem band_op_on (g : BandGroup e π₀) (b : κ) (v : axis e (bandSet π₀ b)) :
    bandOp e π₀ g (v:E) = (g b v:E) := by
  by_cases t : b ∈ bandIds π₀
  · rw [bandOp,sum_apply,sum_eq_single_of_mem b t]
    · exact lift_on (axis e (bandSet π₀ b)).subtypeₗᵢ (op (g b)) v
    intro c _ n
    rw [lift_apply,down_orthogonal (band_orthogonal e π₀ (Ne.symm n) v.prop),map_zero,map_zero]
  rw [band_vanish e t v]
  simp

theorem band_op_mul (g h : BandGroup e π₀) :
    bandOp e π₀ (g*h) = bandOp e π₀ g*bandOp e π₀ h := by
  apply basis_ext e
  intro i
  let v : axis e (bandSet π₀ (π₀ i)) := ⟨e i,band_axis e π₀ i⟩
  change bandOp e π₀ (g*h) (v:E) = bandOp e π₀ g (bandOp e π₀ h (v:E))
  rw [band_op_on,band_op_on,band_op_on]
  rfl

theorem band_op_one (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    bandOp e π₀ 1 = 1 := by
  apply basis_ext e
  intro i
  exact band_op_on (e:=e) (π₀:=π₀) 1 (π₀ i) ⟨e i,band_axis e π₀ i⟩

theorem band_op_rev (g : BandGroup e π₀) :
    bandOp e π₀ g⁻¹ = adjoint (bandOp e π₀ g) := by
  simp only [bandOp,map_sum,lift_adjoint,reverse_adj,Pi.inv_apply]

end Front
end BGT.Gap.Power.Rotations
