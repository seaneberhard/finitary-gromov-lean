/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandEstimate

/-! Concrete spectral bands at inverse-cubic cosine resolution. -/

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


open scoped Classical

def angleBand (X : Rot E) : Fin (finrank ℝ E) → Set ℝ :=
  specCode (angleValues X) (8 * dR E^3)⁻¹

def bandSpace (X : Rot E) (b : Set ℝ) :=
  axis (angleBasis X) (bandSet (angleBand X) b)

theorem angle_band_near (p : 1 ≤ dR E) (l₀ : l ≤ finrank ℝ E)
    (i j : Fin (finrank ℝ E)) (e : angleBand X i = angleBand X j) :
    (l:ℝ)^2 * |angleValues X i-angleValues X j| ≤ 1/4 := by
  have a := spec_near (c₁:=angleValues X) (ρ:=(8*dR E^3)⁻¹) e (by positivity)
  rw [Fintype.card_fin] at a
  have h : (l:ℝ) ≤ dR E := by unfold dR;exact_mod_cast l₀
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) a
    (abs_nonneg _) (sq_nonneg _)).trans ?_
  change dR E^2 * ((dR E+1)*(8*dR E^3)⁻¹) ≤ 1/4
  field_simp
  linarith only [p]

theorem angle_band_loss (p : 0 < l) (l₀ : l ≤ finrank ℝ E) (pm : 0 < m)
    (high : dR E-realTr P.starProjection ≤ a*dR E)
    (power : dR E * (∑ n ∈ range l, tau (P.starProjection*op (X^n))^2) ≤ b*l*m) :
    ((bandLoss (angleBand X) m).card:ℝ) ≤ (2*a+8*b)*dR E := by
  have d : 1 ≤ dR E := by unfold dR;exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  exact band_loss_bound (angle_diag X) (zero_lt_one.trans_le d) p pm
    (angle_band_near d l₀) high power

theorem band_dimension (X : Rot E) (z : Set ℝ) (h : z ∈ lightIds (angleBand X) m) :
    finrank ℝ (bandSpace X z) ≤ m := by
  rw [bandSpace,axis_rank];exact (mem_filter.mp h).2

theorem band_separation (X : Rot E) (z : Set ℝ) :
    Separated (bandSet (angleBand X) z) (angleValues X) (8 * dR E^3)⁻¹ := by
  intro i h j w
  apply spec_apart
  intro e
  exact w ((band_point _ _ _).mpr (e.symm.trans ((band_point _ _ _).mp h)))

end Front
end BGT.Gap.Power.Rotations
