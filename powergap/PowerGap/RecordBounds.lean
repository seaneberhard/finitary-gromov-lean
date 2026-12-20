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

set_option exponentiation.threshold 1200000

variable {t i h m : ℕ} {big : 600001 ≤ t}

theorem scale_floor (big : 600001 ≤ t) (i : ℕ) :
    (tower t 201120)⁻¹ ≤ (outer big).δ i := by
  let z := tower t 133000
  have p : 1 ≤ z := tower_one _ _
  have tp : 1 ≤ t := by omega
  have cheap := stage_total big
  have e : z^(stageCount t+2) ≤ tower t 201120 := by
    unfold z tower
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ cheap).trans
        ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide))))
  change _ ≤ gap _ z i
  rw [gap,← one_div]
  apply div_le_div₀ (by positivity) _ (by positivity) e
  linarith only [show 1 ≤ z^i from one_le_pow₀ p]

theorem record_cost (big : 600001 ≤ t) (dim : m ≤ t^91450) :
    (t^201120+3)*m ≤ t^400340 := by
  have tp : 0 < t := by omega
  have a : t^201120+3 ≤ t^201121 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a dim).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem record_fits (big : 600001 ≤ t) (i h : ℕ) :
    (tower t 201120)⁻¹+2*(blockTrack t i h*tower t 132960) ≤
      blockTrack t i h*tower t 132985 := by
  have a := (scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 132960 ≤ tower t 132985 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 132960 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 132960)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {P : Submodule ℝ F}

theorem Ready.matrix_space (a : Ready big i h s B J K)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ U ∈ relatives s B, commError P.starProjection (R U) ≤
      blockTrack t i h*tower t 132960)
    (dim : finrank ℝ P ≤ t^91450)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K (t^(splitSize t (finrank ℝ E))) (tower t 4)⁻¹ :=
  a.cells.fixed_vector R T small action
    (fun b hb x hx => fixed _ (mem_image.mpr ⟨(b,x),mem_product.mpr ⟨hb,hx⟩,rfl⟩))
    (mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos _ _).le)
    (record_fits big i h) (record_cost big dim) v norm

end BGT.Gap.Power.Rotations
