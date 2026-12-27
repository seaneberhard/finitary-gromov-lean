/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandPolar

/-! Orthogonal maps on individual bands and comparison with an ambient rotation. -/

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

variable [DecidableEq ι]


abbrev BandGroup (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :=
  ∀ b, Rot (axis e (bandSet π₀ b))

def Tracks (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (X : Rot E) (U : BandGroup e π₀) (δ : ℝ) :=
  ∀ b, Shadows (axis e (bandSet π₀ b)).subtypeₗᵢ X (U b) δ

variable {g₁ g₂ : BandGroup e π₀}

omit [FiniteDimensional ℝ E] [DecidableEq ι]

theorem Tracks.inv (w : Tracks e π₀ X g₁ δ) : Tracks e π₀ X⁻¹ g₁⁻¹ δ :=
  fun b => (w b).symm

theorem Tracks.mul (u : Tracks e π₀ X g₁ δ) (v : Tracks e π₀ Y g₂ ε) :
    Tracks e π₀ (X*Y) (g₁*g₂) (δ+ε) := by
  rw [add_comm];exact fun b => (u b).mul (v b)

theorem Tracks.increase (u : Tracks e π₀ X g₁ δ) (l : δ ≤ ε) : Tracks e π₀ X g₁ ε :=
  fun b v => (u b v).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))

theorem Tracks.id (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    Tracks e π₀ 1 1 0 := by
  intro b x
  change ‖(x:E)-(x:E)‖ ≤ _
  simp

end Front
end BGT.Gap.Power.Rotations
