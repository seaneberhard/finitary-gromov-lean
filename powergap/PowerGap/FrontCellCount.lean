/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandPacking

/-! A finite bound for a cell of conjugators, conditional on the lower-dimensional packing scales. -/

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
variable {plan : BandPlan (finrank ℝ E) n}


def FitsBands (X : Rot E) (plan : BandPlan (finrank ℝ E) n) :=
  ((bandLoss (angleBand X) n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ)

theorem FieldDesign.cell_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22700000) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 22710000 η) T
      (heightN t 22700000) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (h : ∀ Z ∈ A₁, ∀ Y ∈ A₁, ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    A₁.card < 2^(plan.q 0) := by
  by_cases ne : A₁.Nonempty
  · obtain ⟨Z,r⟩ := ne
    have a := height_le z.big (by decide : 22700000 ≤ 22702000)
    have g (Y : Rot E) (y : Y ∈ A₁) :=
      m.cell_action z (v.weaken a (Subset.refl _)) ((w _ y).weaken a (Subset.refl _))
      ((w _ r).weaken a (Subset.refl _)) (h _ r _ y)
    choose! G k using g
    refine m.band_packing z fit bands A₁ (fun Y => Z⁻¹*Y) G
      (fun _ y => (w _ r).inv.mul (w _ y)) k ?_
    intro U u V q l
    rw [shift_distance]
    exact sep _ u _ q l
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  positivity

end Front
end BGT.Gap.Power.Rotations
