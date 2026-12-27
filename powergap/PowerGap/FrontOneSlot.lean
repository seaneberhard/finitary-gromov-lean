/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakCapture

/-! Every sufficiently stable covariance is flat on the complement of the chosen extension. -/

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


theorem Selected.one_slot (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (c : Covariance W)
    (fix : Fixed (relatives u B) id W ((testScale t)^4*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ 3/(finrank ℝ E:ℝ)*‖x‖^2 := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 53935000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  obtain ⟨a,dim,step,_⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  have lo := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨budget,pay⟩ := peak_budget a pos dim step lo
  have w := peak_control (θ:=5/(2*(finrank ℝ E:ℝ))) (g:=((testScale t)^4)⁻¹) c fix (by positivity) (by positivity) (peak_half big) budget
    (d.captured z cap stop ext) x hx
  exact w.trans (mul_le_mul_of_nonneg_right pay (sq_nonneg _))


end Front
end BGT.Gap.Power.Rotations
