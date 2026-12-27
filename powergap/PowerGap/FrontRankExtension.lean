/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRankChoice

/-! Extending a chosen field projection on every affordable subfamily. -/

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


def localError (t : ℕ) := 3*((rankStep t)⁻¹+(rankStep t)⁻¹)

theorem Selected.extension (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) :
    ∃ C, Extension J K (relatives v B) P C (t^53935000) (t^22435000)
      (rankStep t * rankTime t k η i) (rankTime t k η (i+1)) (localError t) := by
  obtain ⟨tp,ep,room,dim⟩ := z.room
  obtain ⟨a,l,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have big := (rank_width z.big).1
  have x : ((2^(t^100000):ℕ):ℝ) = rankStep t := by
    rw [rankStep,tower,Nat.cast_pow,Nat.cast_ofNat]
  have y := d.capture sub z.units z.left z.right (z.rigid _ (d.keep tp cap sub)) room
    (m:=2^(t^100000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans l) l (by rw [x]; exact h) r
  rw [x] at y
  exact y

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem local_small (big : 120000000 ≤ t) :
    0 ≤ localError t ∧ localError t ≤ 1/4 := by
  have a := (rank_width big).1
  have b := inv_small a (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at b
  unfold localError
  exact ⟨by positivity,by linarith only [b]⟩

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem extra_count (tp : 0 < t) (h : t^22435000*n ≤ t^53935000) :
    n ≤ t^31500000 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos tp 22435000)
  rw [← pow_add]
  exact h


end Front
end BGT.Gap.Power.Rotations
