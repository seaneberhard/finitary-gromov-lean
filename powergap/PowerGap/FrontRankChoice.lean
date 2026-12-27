/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRankBounds

/-! Choosing a stable subspace with or without a change of labels. -/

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


abbrev Selected (t k b : ℕ) (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (η : ℝ) (i : ℕ) (u : Finset I) (P : Submodule ℝ E) :=
  WindowAt s B J K (t^53935000) b (t^22435000) (rankTime t k η) i u P

theorem FieldData.rank_choice (z : FieldData t p s B J K η) (k b : ℕ) :
    ∃ i u P, Selected t k b s B J K η i u P := by
  have h := z.room.1
  have d := z.room.2.1
  have c := tower_pos t 22830000
  apply select_window z.ne (by positivity)
  unfold rankTime
  rw [pow_zero]
  positivity

theorem FieldData.rank_fixed (z : FieldData t p s B J K η) (k : ℕ) :
    ∃ i P, Selected t k 0 s B J K η i s P := by
  obtain ⟨i,u,P,a⟩ := z.rank_choice k 0
  have c := a.sub.2.2
  rw [mul_zero,pow_zero,one_mul] at c
  have r := eq_of_subset_of_card_le a.sub.1 c
  subst u
  exact ⟨i,P,a⟩

theorem Selected.keep (d : Selected t k b s B J K η i u P)
    (tp : 0 < t) (cap : b ≤ t^58687700) (sub : Shrink u v (2^b)) :
    Shrink s v (2^(t^81122800)) := by
  have g := add_cost d.sub sub
  rw [← Nat.succ_mul] at g
  exact raise_cost g (rank_labels tp cap d.step)


end Front
end BGT.Gap.Power.Rotations
