/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRankExtension

/-! The selected space adds at most t^31500000 directions after a restriction, even for real tests. -/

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


theorem Selected.additional (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^53935000) (t^22435000)
      (rankStep t * rankTime t k η i) (rankTime t k η (i+1)) (localError t) ∧
      finrank ℝ C ≤ finrank ℝ P + t^31500000 := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  have x := extra_count z.room.1 c.added
  exact ⟨C,c,(finrank_add_inf_finrank_orthogonal c.le).symm.le.trans
    (Nat.add_le_add_left x _)⟩

theorem Selected.small (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (rankStep t*rankTime t k η i)) :
    finrank ℝ T ≤ t^31500000 := by
  obtain ⟨C,c⟩ := d.extension z cap stop sub
  obtain ⟨a,f⟩ := local_small z.big
  obtain ⟨tp,ep,_,_⟩ := z.room
  obtain ⟨l,g,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have w := (rank_width z.big).1
  have x := le_mul_of_one_le_left (l.trans g)
    (one_le_pow₀ (show 1 ≤ rankStep t by linarith) (n:=30))
  have fee : rankStep t*rankTime t k η i ≤ η*tower t 22840000 := by
    linarith only [x,l,g,h,r]
  have e := small_fixed (z.rigid _ (d.keep tp cap sub)) fee half fix
  exact extra_count tp (c.residual_rank a f orth e fix)


end Front
end BGT.Gap.Power.Rotations
