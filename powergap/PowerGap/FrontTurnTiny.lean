/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnAbsorb

/-! An inverse-polynomial commutator of normal words is exponentially small. -/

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


theorem FieldDesign.turn_tiny (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22704000) X)
    (v : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22704000) Y)
    (h : 4 * dR E^5 * commError (op X) Y ≤ 1)
    (s₁ : commError (op X) Y ≤ 1/10^10) :
    commError (op X) Y ≤ (tower t 22714000)⁻¹ := by
  have a := height_factor z.big (le_refl (heightN t 22704000)) (by decide)
    (by decide : 22704000 < 22706000) (by decide : 4 ≤ 80000)
  have b := height_le z.big (by decide : 22704000 ≤ 22708000)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have f := pow_subset_pow_right o
    (window_mono z.big (by decide : 22710000 ≤ 22718000) η)
  have g : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22706000) (turnComm X Y) :=
    (((u.inv.mul v.inv).mul u).mul v).weaken (by omega) (Subset.refl _)
  obtain ⟨j,l,n⟩ := g
  have e := (m.normalized_gap z n l (by
    refine (vec_bound _).trans ?_
    rw [turn_norm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
      (commError_nonneg _ _) s₁ 2).trans (by norm_num)) (Nat.cast_nonneg _))).2
  obtain ⟨_,i,k⟩ := u.weaken b f
  obtain ⟨_,r,y⟩ := v.weaken b f
  have c := turn_collision (ε:=(tower t 22716000)⁻¹) (diff_turn X Y) (by rw [error_offset];exact e _ i _ k)
    (by rw [error_offset];exact e _ r _ y)
  rw [turn_norm] at c
  have d : 1 ≤ dR E := by
    unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by have := z.high;omega)
  have w := turn_absorb d (commError_nonneg _ _)
    (inv_nonneg.mpr (tower_pos _ _).le) h c
  have a₁ := dim_fee z.big z.dim (by decide : 3 < 22714000)
    (by norm_num : (8:ℝ) ≤ 80000) (by have := z.big;omega : 5+1 ≤ t)
  have a₂ := inv_gap z.big (by decide : 22714000 < 22716000) a₁
    (by have := z.big;omega : 2+1 ≤ t)
  exact le_of_sq_le_sq (w.trans a₂) (inv_nonneg.mpr (tower_pos _ _).le)

end Front
end BGT.Gap.Power.Rotations
