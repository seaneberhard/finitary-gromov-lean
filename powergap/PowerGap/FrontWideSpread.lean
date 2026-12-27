/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandFee

/-! A weak operator bound suffices for spread after either one or two tensor contractions. -/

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


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {Ω : Type} [Fintype Ω] {x : Ω → E}

theorem Selected.wide_spread (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (supp : ∀ j, x j ∈ Pᗮ) (flat : power t 31500000 * ‖mat (raw x)‖ ≤ 1/8)
    (fix : Fixed (relatives v B) id (mat (raw x)) (passTime t k η i)) :
    Spread (t^53935000) (mat (raw x)) := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 53935000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  obtain ⟨a,dim,step,_,room⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  obtain ⟨lo,ge,_,_⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have time := lo.trans (ge.trans (wide_budget z.big lo).1)
  have budget := pass_budget a dim pos.le time
  have pay := (peak_budget a pos dim step lo).2
  obtain ⟨f,l,e⟩ := exists_diagonal (raw_cov en).symm
  obtain ⟨nn,tr,_⟩ := diag_data (raw_cov en) e
  obtain ⟨o,sz,sep,hi,low⟩ := cut_positive (inv_pos.mpr (pow_pos ap 4))
    (show 0 < 5/(2*(finrank ℝ E:ℝ)) by positivity) (peak_half big) nn tr
  rw [Fintype.card_fin] at low
  have stable : Fixed (relatives v B) id (axis f o).starProjection (wideTime t k η i) := by
    intro U h
    have m := e.cut (X:=op U) sep (inv_pos.mpr (pow_pos ap 4)) (fix U h)
    rw [Fintype.card_fin] at m
    exact m.trans budget
  have rank := d.wide_small z cap stop sub (band_rank e supp (by positivity) hi)
    (by rw [axis_rank];omega) stable
  rw [axis_rank] at rank
  have a₀ := (le_add_of_nonneg_right (sq_nonneg _)).trans pay
  exact band_spread e nn mass (by positivity) low (pass_room pos room a₀) rank flat

end Front
end BGT.Gap.Power.Rotations
