/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Record

/-! An explicit dyadic recording of small spaces in the strong family, with enough room to test every unit vector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {t i h m : ℕ} {big : 600001 ≤ t}

theorem scale_floor (big : 600001 ≤ t) (i : ℕ) :
    (tower t 235000)⁻¹ ≤ (strong big).δ i := by
  let z := tower t 61500
  have p : 1 ≤ z := tower_one _ _
  have tp : 1 ≤ t := by omega
  have cheap : 2*t^170000+2 ≤ t^170001 := by
    have a : 1 ≤ t^170000 := one_le_pow₀ tp
    exact le_trans (by omega : 2*t^170000+2 ≤ 4*t^170000)
      ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)
  have e : z^(2*t^170000+2) ≤ tower t 235000 := by
    unfold z tower
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ cheap).trans
        ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide))))
  change _ ≤ gap _ z i
  rw [gap,← one_div]
  apply div_le_div₀ (by positivity) _ (by positivity) e
  linarith only [show 1 ≤ z^i from one_le_pow₀ p]

theorem record_cost (big : 600001 ≤ t) (dim : m ≤ t^84500) :
    (t^235000+3)*m^2 ≤ t^410000 := by
  have tp : 0 < t := by omega
  have a : t^235000+3 ≤ t^235001 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a (Nat.pow_le_pow_left dim 2)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem record_fits (big : 600001 ≤ t) (i h : ℕ) :
    (tower t 235000)⁻¹+2*(scalarTrack t i h*tower t 56000) ≤
      scalarTrack t i h*tower t 57000 := by
  have a := (scale_floor big i).trans (track_base big i h)
  have b : 3*tower t 56000 ≤ tower t 57000 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 56000 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (stage_δ big i).le.trans (track_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 56000)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {P : Submodule ℝ F}

theorem Ready.matrix_space (a : Ready big i h s B J K)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (R U) ≤
      scalarTrack t i h*tower t 56000)
    (dim : finrank ℝ P ≤ t^84500)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K (t^130000) (tower t 4)⁻¹ :=
  a.cells.matrix_space R T small action
    (fun b hb x hx => fixed _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩))
    (mul_nonneg ((stage_δ big i).le.trans (track_base big i h)) (tower_pos _ _).le)
    (record_fits big i h) (record_cost big dim) v norm

end BGT.Gap.Power.Rotations
