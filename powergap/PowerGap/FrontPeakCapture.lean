/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakScale

/-! A single enlarged projection handles all one-slot tests on the unchanged label set. -/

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


abbrev RetainedX (t k i : ℕ) (u : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (η : ℝ) (P C : Submodule ℝ E) :=
  Extension J K (relatives u B) P C (t^53935000) (t^22435000)
    (rankStep t*rankTime t k η i) (rankTime t k η (i+1)) (localError t)


theorem Selected.same (d : Selected t k b s B J K η i u P) :
    Shrink u u (2^b) :=
  ⟨Subset.rfl,d.sub.2.1,Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem Selected.enlarge (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      finrank ℝ C ≤ finrank ℝ P + t^31500000 :=
  d.additional z cap stop d.same

theorem Selected.captured (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C) (T : Submodule ℝ E)
    (size : finrank ℝ T ≤ finrank ℝ E / 2)
    (fix : Fixed (relatives u B) id T.starProjection (rankStep t*rankTime t k η i))
    (x : E) (hx : x ∈ Cᗮ) :
    ‖T.starProjection x‖ ≤ localError t*‖x‖ := by
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have p := (rank_width z.big).1
  have m := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t 22840000 := by
    linarith only [m,l,g,h,r]
  have rank := small_fixed (z.rigid _ (d.keep z.room.1 cap d.same)) fee
    (by omega : 2*finrank ℝ T ≤ finrank ℝ E) fix
  exact ext.cap.unit rank fix hx


end Front
end BGT.Gap.Power.Rotations
