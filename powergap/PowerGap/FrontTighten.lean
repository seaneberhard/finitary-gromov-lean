/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontForceTriple

/-! Keep the actual tolerance of the enlarged projection for a second, weaker spectral test. -/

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


def tightTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  9*(rankStep t ^ 30*(rankStep t * rankTime t k η i))

theorem WindowAt.reduce (d : WindowAt s B J K r b N θ i u P) (hi : δ ≤ θ (i+1)) :
    WindowAt s B J K r b N (fun j => if j = i+1 then δ else θ j) i u P := by
  refine ⟨d.step,d.sub,d.rank,d.field,?_,?_⟩
  · simp only [show i ≠ i+1 by omega, ite_false]
    exact d.fixed
  intro v sub C rk fld fix
  simp only [ite_true] at fix
  exact d.next v sub C rk fld (fun _ h => (fix _ h).trans hi)

theorem Selected.tight (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      Fixed (relatives u B) id C.starProjection (tightTime t k η i) ∧
      finrank ℝ C ≤ finrank ℝ P + t^31500000 := by
  obtain ⟨tp,ep,room,dim⟩ := z.room
  obtain ⟨a,l,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have big := (rank_width z.big).1
  have x : ((2^(t^100000):ℕ):ℝ) = rankStep t := by
    rw [rankStep,tower,Nat.cast_pow,Nat.cast_ofNat]
  have w := d.reduce (show tightTime t k η i ≤ rankTime t k η (i+1) from h)
  have y := w.capture d.same z.units z.left z.right (z.rigid _ (d.keep tp cap d.same)) room
    (m:=2^(t^100000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans l) (by simpa using l) (by rw [x,ite_eq_left rfl]; exact le_rfl)
    (by rw [ite_eq_left rfl]; exact h.trans r)
  rw [x,ite_eq_left rfl] at y
  obtain ⟨C,c⟩ := y
  refine ⟨C,⟨c.le,c.rank,c.added,c.field,fun _ g => (c.fixed _ g).trans h,c.cap⟩,c.fixed,?_⟩
  exact (finrank_add_inf_finrank_orthogonal c.le).symm.le.trans
    (Nat.add_le_add_left (extra_count tp c.added) _)

end Front
end BGT.Gap.Power.Rotations
