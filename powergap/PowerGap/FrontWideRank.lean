/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWideTime

/-! A bound on the extra rank for tests made after applying all three projections. -/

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


theorem Selected.wide_small (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (wideTime t k η i)) :
    finrank ℝ T ≤ t^31500000 := by
  obtain ⟨tp,ep,room,_⟩ := z.room
  obtain ⟨a,l,_,r⟩ := rank_adjacent z.big ep.le d.step stop
  obtain ⟨big,dim,_⟩ := z.test_room
  obtain ⟨h,j,o,e⟩ := wide_budget z.big a
  have x : ((2^(t^1000):ℕ):ℝ) = testScale t := by
    rw [testScale,tower,Nat.cast_pow,Nat.cast_ofNat]
  have low := l.trans (h.trans j)
  have hard := z.rigid _ (d.keep tp cap sub)
  obtain ⟨C,c⟩ := d.capture sub z.units z.left z.right hard room
    (m:=2^(t^1000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans low) low (by rw [x]; exact e) r
  rw [x] at c
  have rank := small_fixed hard (o.trans (e.trans r)) half fix
  have num := inv_small big (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at num
  exact extra_count tp (c.residual_rank (by positivity) (by linarith only [num]) orth rank fix)

end Front
end BGT.Gap.Power.Rotations
