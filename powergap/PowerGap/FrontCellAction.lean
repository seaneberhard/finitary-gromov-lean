/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandLetters

/-! For a cell of conjugators all relative elements have accurate block actions. -/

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

theorem FieldDesign.cell_action (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (v : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22702000) X)
    (y : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22702000) Y)
    (r : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22702000) Z)
    (h : ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    ∃ g : BandGroup (angleBasis X) (angleBand X),
      Tracks (angleBasis X) (angleBand X) (Z⁻¹*Y) g (2*(tower t 22712000)⁻¹) := by
  have a := height_factor z.big (le_refl (heightN t 22702000)) (by decide)
    (by decide : 22702000 < 22704000) (by decide : 2 ≤ 80000)
  have d : 1 ≤ dR E := by
    unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by have := z.high;omega)
  rw [← conjugate_distance] at h
  obtain ⟨u,w⟩ := cell_small d h
  have c := m.turn_tiny z (v.weaken (by omega) (Subset.refl _))
    ((r.inv.mul y).weaken (by omega) (Subset.refl _)) u w
  have fee := dim_fee z.big z.dim (by decide : 3 < 22712000)
    (by norm_num : (8:ℝ) ≤ 80000) (by have := z.big;omega : 5+1 ≤ t)
  apply small_band_action (zero_lt_one.trans_le d) c (inv_fee z.big (by decide) fee)
  exact inv_lt_one_of_one_lt₀ ((by norm_num : (1:ℝ)<80000).trans_le
    (tower_big (by have := z.big;omega) _ (by decide)))

end Front
end BGT.Gap.Power.Rotations
