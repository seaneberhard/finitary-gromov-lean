/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPulseNoise

/-! Use the actual law and dimension to supply the small rotation argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}


theorem FieldDesign.pulse_data (m : FieldDesign t p D T J K Q law η)
    (z : FieldData t p s B J K η) (a : RootWindow t u) :
    PulseData law u Q J K (power t 400000000) := by
  have b := a.big
  have g : 4 ≤ momentOrder u (finrank ℝ E) :=
    (show 4 ≤ u by omega).trans ((le_self_pow₀ (by omega) (by decide : 65 ≠ 0)).trans
      (moment_order_base b _))
  have o := root_coeff z.big z.dim
  exact ⟨z.units,m.moments a z.room.1 ((Nat.zero_le _).trans_lt z.high) z.dim,g,
    (pulse_ranks z.big z.high.le m.rank).1,o.1,o.2.1⟩

theorem FieldDesign.pulse_cut (m : FieldDesign t p D T J K Q law η)
    (z : FieldData t p s B J K η) (a : RootWindow t u) :
    PulseCut u (finrank ℝ E) (finrank ℝ Q) (t^10) (t^106800000) 2 (t^53500000)
      (power t 400000000) (tower t 22724000)⁻¹ (tower t 10)⁻¹ (10*(tower t 22830000)⁻¹) := by
  have g := z.big
  have b : 6000001 ≤ t := by omega
  obtain ⟨x,y,f⟩ := pulse_noise g a z.dim
  obtain ⟨_,l,h⟩ := pulse_ranks g z.high.le m.rank
  exact ⟨inv_pos.mpr (tower_pos _ _),inv_anti₀ (tower_pos _ _) (tower_mono b (by decide)),
    inv_le_one_of_one_le₀ (tower_one _ _),(mul_inv_cancel₀ (tower_pos t 10).ne').symm.le,
    mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le),x,y,f,(root_coeff g z.dim).2.2,
    pulse_size g,l,h⟩

end Front
end BGT.Gap.Power.Rotations
