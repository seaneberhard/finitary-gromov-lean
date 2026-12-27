/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSquare

/-! Choosing actual letters as centres without assuming the centres of the long cover are separated. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

theorem packed_reps (D : Finset (Rot E)) :
    ∃ C ⊆ D, Packed C ∧ ∀ x ∈ D, ∃ y ∈ C, ‖op x-op y‖ ≤ 1/2000 := by
  classical
  let sets := D.powerset.filter Packed
  have e : ∅ ∈ sets := by simp [sets,Packed]
  obtain ⟨C,h,m⟩ := exists_max_image sets Finset.card ⟨_,e⟩
  obtain ⟨sub,pac⟩ := mem_filter.mp h
  have a := mem_powerset.mp sub
  refine ⟨C,a,pac,?_⟩
  intro x hx
  by_contra! z
  have p : x ∉ C := by
    intro u
    have k := z x u
    rw [sub_self,norm_zero] at k
    norm_num at k
  have fresh : Packed (insert x C) := by
    intro i hi j hj ne
    rcases mem_insert.mp hi with ei|mi <;> rcases mem_insert.mp hj with ej|mj
    · exact (ne (ei.trans ej.symm)).elim
    · rw [ei]
      exact z _ mj
    · rw [ej,norm_sub_rev]
      exact z _ mi
    · exact pac _ mi _ mj ne
  have t := m (insert x C) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx a),fresh⟩)
  rw [card_insert_of_notMem p] at t
  exact (Nat.lt_succ_self _).not_ge t

end Front
end BGT.Gap.Power.Rotations
