/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCellAction

/-! Orthogonality and coordinates of the spectral summands. -/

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


omit [FiniteDimensional ℝ E] in
theorem band_axis (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) (i : ι) :
    e i ∈ axis e (bandSet π₀ (π₀ i)) :=
  subset_span ⟨(⟨i,(band_point _ _ _).mpr rfl⟩ : bandSet π₀ (π₀ i)),rfl⟩

theorem band_orthogonal (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    {b c : κ} (h : b ≠ c) :
    axis e (bandSet π₀ b) ≤ (axis e (bandSet π₀ c))ᗮ := by
  classical
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  change e i ∈ (axis e (bandSet π₀ c))ᗮ
  rw [← starProjection_apply_eq_zero_iff,axis_proj]
  have w : i.val ∉ bandSet π₀ c := fun v => h
    (((band_point _ _ _).mp i.prop).symm.trans ((band_point _ _ _).mp v))
  rw [ite_eq_right w,zero_smul]

theorem down_orthogonal (h : v ∈ Pᗮ) :
    down P.subtypeₗᵢ v = 0 := by
  have a : ⟪down P.subtypeₗᵢ v,down P.subtypeₗᵢ v⟫ = 0 := by
    rw [down,adjoint_inner_right]
    exact h _ (down P.subtypeₗᵢ v).prop
  exact inner_self_eq_zero.mp a

omit [FiniteDimensional ℝ E] in
theorem band_vanish (e : OrthonormalBasis ι ℝ E) (h : u₀ ∉ bandIds π₀)
    (v : axis e (bandSet π₀ u₀)) : v = 0 := by
  suffices s : axis e (bandSet π₀ u₀) ≤ ⊥ by
    exact Subtype.ext (show (v:E) = 0 from s v.prop)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact False.elim (h (((band_point _ _ _).mp i.prop) ▸ band_mem π₀ i))

end Front
end BGT.Gap.Power.Rotations
