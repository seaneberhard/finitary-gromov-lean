/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalMargins

/-! Uniform displacement and commutation for normal words on a fixed operator ball. -/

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


theorem FieldDesign.normal_energy (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22718000 η) T n X)
    (le : n ≤ heightN t 22708000) (sm : ‖offset X‖ ≤ 1/4) :
    EnergyBound X (tower t 22716000)⁻¹ := by
  obtain ⟨a,b,c,_⟩ := normal_margin z.big z.large le
  have d := (pulse_ranks z.big z.high.le m.rank).1
  exact u.spread z.units m.field (by omega) (by omega) m.quiet
    (by positivity) (inv_nonneg.mpr (tower_pos _ _).le) (inv_nonneg.mpr (tower_pos _ _).le)
    a (m.normal_columns z u le sm) b c

theorem FieldDesign.normal_commute (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22718000 η) T n X)
    (v : NormalWord ((relatives s B)^windowN t 22718000 η) T k Y)
    (l : n ≤ heightN t 22708000) (r : k ≤ heightN t 22708000)
    (sm : ‖offset X‖ ≤ 1/8) :
    commError (op X) Y ≤ (tower t 22716000)⁻¹ := by
  rw [error_reversed]
  exact (m.normal_test z v _ (m.normal_long z u l) sm).trans
    (normal_margin z.big z.large r).2.2.2

theorem FieldDesign.normal_good (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22718000 η) T n X)
    (v : NormalWord ((relatives s B)^windowN t 22718000 η) T n Y)
    (l : n ≤ heightN t 22706000)
    (sm : ‖vec (offset X)‖^2 ≤ dR E/8) (q : commError (op X) Y ≤ 1/8) :
    commError (op X) Y ^ 2 ≤ (tower t 22712000)⁻¹ := by
  have a := height_factor z.big l (by decide) (by decide : 22706000 < 22708000)
    (by decide : 4 ≤ 80000)
  have e : ‖offset (turnComm X Y)‖ ≤ 1/8 := (turn_norm _ _).le.trans q
  have w := m.normal_energy z (u.turn v) a (e.trans (by norm_num))
  have c := m.normal_commute z (u.turn v) v a (by omega) e
  have h := z.high
  have d : 0 < dR E := by unfold dR;exact_mod_cast (by omega : 0 < finrank ℝ E)
  rw [← turn_norm]
  refine (energy_reverse w sm d).trans ?_
  linarith only [c,inv_const z.big (by decide : 22712000 < 22716000)
    (by decide) (by norm_num : (18:ℝ) ≤ 80000)]

end Front
end BGT.Gap.Power.Rotations
