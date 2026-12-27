/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandPrice

/-! The local bound for families of corrected actions over every required length. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}


omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem BandPlan.FitsCell.diameter (fit : plan.FitsCell t) (x : ℝ)
    (h : x ≤ 27*plan.c*(finrank ℝ E:ℝ)) :
    2*x+8*dR E*((tower t 22704000)⁻¹)^2 ≤ dR E/10^20 := by
  obtain ⟨_,a,b,l,_⟩ := fit
  have q := (inv_pos.mpr (tower_pos t 22704000)).le
  have u := pow_le_pow_left₀ q
    (show (tower t 22704000)⁻¹ ≤ 1/10^12 by linarith only [b,l]) 2
  change x ≤ 27*plan.c*dR E at h
  linarith only [h,mul_le_mul_of_nonneg_right a (dR_nonneg E),
    mul_le_mul_of_nonneg_left u (dR_nonneg E),dR_nonneg E]

theorem FieldDesign.band_cap (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (w : HasLifts e π₀ s₁ ((relatives s B)^windowN t 22710000 η)
      T (heightN t 22700000+heightN t 22700000) (2*(tower t 22712000)⁻¹))
    (U : Finset (BandGroup e π₀)) (sub : U ⊆ s₁^plan.span)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖)
    (small : ∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤
      (27*plan.c)*(finrank ℝ E:ℝ)) :
    U.card ≤ 2^(plan.v*4) := by
  have a := cell_correction z.big z.dim fit.1
  have l := cell_total_length z.big fit.1
  have g := w.pow plan.span
  have aux (x) (hx : x ∈ U) : ∃ Y, AtMost ((relatives s B)^windowN t 22710000 η)
      T (heightN t 22702000) Y ∧ ‖op Y-bandOp e π₀ x‖ ≤ (tower t 22704000)⁻¹ := by
    obtain ⟨Y,y,b⟩ := g x (sub hx)
    exact ⟨Y,y.weaken l (Subset.refl _), (b.norm (by
      have := tower_pos t 22712000;positivity)).trans a⟩
  choose! R c r using aux
  have h := fit.2.2.2.1
  refine m.local_count z U R c ?_ ?_ (by linarith only [h] :
    4*(tower t 22704000)⁻¹ ≤ plan.η/2) fit.2.2.2.2
  · intro x hx y hy
    exact (hs_compare (r x hx) (r y hy)).trans (fit.diameter _ (small _ hx _ hy))
  · intro x hx y hy ne
    have a := matrix_compare (M:=bandOp e π₀ x) (N:=bandOp e π₀ y)
      (N₁:=op (R x)) (N₂:=op (R y))
      ((norm_sub_rev _ _).le.trans (r x hx)) ((norm_sub_rev _ _).le.trans (r y hy))
    linarith only [a,h,sep _ hx _ hy ne,plan.eta]

end Front
end BGT.Gap.Power.Rotations
