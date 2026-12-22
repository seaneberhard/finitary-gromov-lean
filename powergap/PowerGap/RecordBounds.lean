/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SingleRecord

/-! The linear cost of recording a single orbit in the upper spectral subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t i h m : ℕ} {big : 6000001 ≤ t}

theorem scale_floor (big : 6000001 ≤ t) (i : ℕ) :
    (tower t 1577970)⁻¹ ≤ (outer big).δ i := by
  let z := tower t 853050
  have p : 1 ≤ z := tower_one _ _
  have tp : 1 ≤ t := by omega
  have cheap := stage_total big
  have e : z^(reservedStages t+2) ≤ tower t 1577970 := by
    unfold z tower
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ cheap).trans
        ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide))))
  change _ ≤ gap _ z i
  rw [gap,← one_div]
  apply div_le_div₀ (by positivity) _ (by positivity) e
  linarith only [show 1 ≤ z^i from one_le_pow₀ p]

theorem record_cost {d : ℕ} (big : 6000001 ≤ t) (dim : m ≤ t^890000) :
    (t^1577970+3)*m ≤ t^(cellIndex t d) := by
  have tp : 0 < t := by omega
  have a : t^1577970+3 ≤ t^1577971 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a dim).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (le_trans (by decide) (cell_base _ _))

theorem record_fits (big : 6000001 ≤ t) (i h : ℕ) :
    (tower t 1577970)⁻¹+2*(blockTrack t i h*tower t 853010) ≤
      blockTrack t i h*tower t 853035 := by
  have a := (scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 853010 ≤ tower t 853035 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 853010 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 853010)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {P : Submodule ℝ F}

theorem Ready.matrix_space (a : Ready big i h s B J K)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (R U) ≤
      blockTrack t i h*tower t 853010)
    (dim : finrank ℝ P ≤ t^890000)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.cells.fixed_vector R T small action
    (fun b hb x hx => fixed _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩))
    (mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos _ _).le)
    (record_fits big i h) (record_cost big dim) v norm

end BGT.Gap.Power.Rotations
