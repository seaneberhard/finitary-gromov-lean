/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCellNet

/-! A packing of conjugates in normalized distance from a projected trace-of-powers test. -/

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


omit [DecidableEq (Rot E)] in
theorem bands_from_powers (pl : 0 < l) (l₀ : l ≤ finrank ℝ E) (pn : 0 < n)
    (high : dR E-realTr P.starProjection ≤ plan.c/4*dR E)
    (power : dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤
      plan.c/16*l*n) : FitsBands X plan := by
  refine (angle_band_loss pl l₀ pn high power).trans_eq ?_
  change _ = plan.c*dR E
  ring

theorem FieldDesign.many_conjugates (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t) (fine : plan.η ≤ cellRadius E)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22700000) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 22710000 η) T
      (heightN t 22700000) Y)
    (sep : UDSeparated A₁ (2*plan.η)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(plan.q 0+plan.v*4) := by
  obtain ⟨D,u,g,a⟩ := m.cell_net z fit bands v w sep (half_pos (lt_of_lt_of_le
    (mul_pos (by norm_num) (inv_pos.mpr (tower_pos t 22704000))) fit.2.2.2.1)).le
      (by linarith only [fine] : 2*(plan.η/2) ≤ cellRadius E)
  have j := height_factor z.big (le_refl (heightN t 22700000)) (by decide)
    (by decide : 22700000 < 22702000) (by decide : 3 ≤ 80000)
  have k (Z) (z : Z ∈ D) : AtMost ((relatives s B)^windowN t 22710000 η)
      T (heightN t 22702000) Z := by
    obtain ⟨Y,h,rfl⟩ := mem_image.mp (u z)
    exact (((w _ h).mul v).mul (w _ h).inv).weaken (by omega) (Subset.refl _)
  obtain ⟨C,h,ap,r⟩ := m.code_extract z k g (by linarith only [fit.2.2.2.1]) fit.2.2.2.2
  refine ⟨C,h.trans u,ap,a.trans ((Nat.mul_le_mul_right _ r).trans_eq ?_)⟩
  rw [pow_add,mul_assoc,mul_comm (2^(plan.v*4))]

end Front
end BGT.Gap.Power.Rotations
