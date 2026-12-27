/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPulseCover

/-! Nearly trivial words have small off-line columns on the complement of the exceptional space. -/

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


open Submodule ContinuousLinearMap
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}


theorem FieldDesign.off_line (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (mem : X ∈ (relatives s B)^reachLong t η)
    (lo : (tower t 22724000)⁻¹ ≤ ‖offset X‖)
    (hi : ‖offset X‖ ≤ invPower t 3000000000) :
    GoodColumns J K Q (offset X) (invPower t 200000000*‖offset X‖) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp ((Nat.zero_le _).trans_lt z.high)
  have l := z.big
  have b : 6000001 ≤ t := by omega
  obtain ⟨u,w⟩ := root_window l
  have f := m.pulse_data z w
  have h : ‖offset X‖ ≤ 1/4 := hi.trans
    ((invPower_tiny b (by decide)).trans (by norm_num))
  have price : (power t 400000000)^5*‖offset X‖ ≤ (invPower t 200000000)^4 := by
    rw [power_pow,invPower_pow]
    exact (mul_le_mul_of_nonneg_left hi (power_pos b _).le).trans (power_inv_bound b (by decide))
  refine f.control (m.pulse_cut z w) (rel_one z.ne) (relatives_inv s B) z.pulse_pack
    ?_ mem lo h price (invPower_pos b _).le
  exact fun a ha => pow_subset_pow_right (rel_one z.ne)
    (Nat.le_mul_of_pos_left _ (show 0 < (2:ℕ)^(t^22726000) by positivity)) (m.atom (rel_one z.ne) ha)

theorem FieldDesign.off_difference (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (mem : X⁻¹*Y ∈ (relatives s B)^reachLong t η)
    (lo : (tower t 22724000)⁻¹ ≤ ‖op Y-op X‖)
    (x : ‖offset X‖ ≤ invPower t 3000000001)
    (y : ‖offset Y‖ ≤ invPower t 3000000001) :
    GoodColumns J K Q (op Y-op X) (2*invPower t 200000000*‖op Y-op X‖) ∧
    GoodColumns J K Q (adjoint (op Y-op X)) (2*invPower t 200000000*‖op Y-op X‖) := by
  have l := z.big
  have b : 6000001 ≤ t := by omega
  have a := invPower_mono b (by decide : (200000000:ℕ) ≤ 3000000001)
  have h : ‖op Y-op X‖ ≤ invPower t 3000000000 := by
    rw [← sub_sub_sub_cancel_right (op Y) (op X) 1]
    exact (norm_sub_le _ _).trans ((add_le_add y x).trans
      ((two_mul _).symm.le.trans (invPower_gain b (by decide) (by norm_num))))
  rw [← relative_norm] at lo h
  exact (m.off_line z mem lo h).unbase (x.trans a) (y.trans a)

end Front
end BGT.Gap.Power.Rotations
