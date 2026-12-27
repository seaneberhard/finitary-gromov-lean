/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalOff

/-! Upgrade the normalized Hilbert--Schmidt ball to a fixed operator ball. -/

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


theorem FieldDesign.normal_spread (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22710000 η) T n X)
    (le : n ≤ heightN t 22706000)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    EnergyBound X (tower t 22706000)⁻¹ := by
  have r := (pulse_ranks z.big z.high.le m.rank).1
  have w : 6000001 ≤ t := le_trans (by decide) z.big
  have a := inv_gap z.big (by decide : 22708000 < 22710000)
    ((by norm_num : (16:ℝ) ≤ 80000).trans (tower_big w _ (by decide))) (by omega : 2+1 ≤ t)
  have b := inv_const z.big (by decide : 22706000 < 22710000)
    (by decide) (by norm_num : (32:ℝ) ≤ 80000)
  have e := six_tiny z.big z.large (by decide : 22708000 ≤ 22830000)
  have c : (n:ℝ)*(((p:ℝ)^6)⁻¹*2+2*(tower t 22708000)⁻¹) ≤ (tower t 22706000)⁻¹ := by
    have l : (n:ℝ) ≤ tower t 22706000 := by rw [← height_cast];exact_mod_cast le
    have f : 4*(n:ℝ)*tower t 22706000 ≤ tower t 22708000 := by
      have k : 4 ≤ tower t 22706000 := le_trans (by norm_num) (tower_big w _ (by decide))
      refine le_trans ?_ (tower_raise w (by decide : 22706000 < 22708000) (by omega : 3 ≤ t))
      rw [pow_succ,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul k l (by positivity) (tower_pos _ _).le)
        (tower_pos _ _).le
    have y : 4*(n:ℝ)*(tower t 22708000)⁻¹ ≤ (tower t 22706000)⁻¹ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
      exact f
    linarith only [y,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)]
  refine u.spread z.units m.field (by omega) (by omega) m.quiet (by positivity)
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_nonneg.mpr (tower_pos _ _).le) a ?_ b c
  intro V v
  exact m.normal_both z (u.back (rel_one z.ne) (relatives_inv s B) v
    (window_add z.big η (by decide) le_rfl (by decide))) le (by rwa [offset_hs])

theorem FieldDesign.normal_upgrade (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22710000 η) T n X)
    (le : n ≤ heightN t 22706000)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    ‖offset X‖ ≤ 1/8 := by
  have b := m.normal_spread z u le h
  have a := z.high
  have g : 0 < dR E := by unfold dR;exact_mod_cast (by omega : 0 < finrank ℝ E)
  have j := inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big
    (le_trans (by decide : 6000001 ≤ 120000000) z.big) 22706000 (by decide))
  unfold EnergyBound at b
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ g
  linarith only [b,h,mul_le_mul_of_nonneg_left j g.le,g]

end Front
end BGT.Gap.Power.Rotations
