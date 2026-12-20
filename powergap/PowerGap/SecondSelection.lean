/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SecondBlock

/-! Stop in a large dimension or apply the second selection to the smaller block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 1200000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 600001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem second_selection (space : finrank ℝ F + i*t^220090 ≤ t^300000)
    (pos : 0 < finrank ℝ F)
    (dens : Dense (t^300000) (t^506400) (t^220090) (finrank ℝ F) (price s A ((outer big).ρ i)))
    (stop : ¬ Splits (outer big) i s A) (ctrl : Pressure big i s A 2) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : DecidableEq (Rot E)) (j r : ℕ) (ρ : ℝ)
      (u : Finset I) (B : I → Rot E), SecondBlock big j r ρ u B := by
  classical
  have tp : 0 < t := by omega
  have hi : i*t^220090 < t^300000 := by omega
  have hi' := outer_index hi
  have width := outer_width big hi
  by_cases large : t^250701 ≤ finrank ℝ F
  · refine ⟨F,_,_,_,_,i,220090,(outer big).ρ i,s,A,?_,?_,?_,Or.inr ⟨rfl,large⟩,
      by linarith only [width],dens.linear_bits big (by decide),second_stable big stop,
      ctrl.weaken⟩
    · omega
    · unfold stageCount;omega
    · exact (Nat.pow_le_pow_right tp (by decide : 206398 ≤ 250701)).trans large
  have e : (innerSchedule big).ρ 0 ≤ (outer big).ρ i := by
    refine le_trans ?_ width
    change widthAt (t^250701) (15/4) 0 ≤ 15/40000
    norm_num [widthAt]
  have val : 2^(finrank ℝ F*t^206399) ≤ price s A ((innerSchedule big).ρ 0) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show finrank ℝ F*t^206399 ≤ 2*(finrank ℝ F*t^206399) by omega)).trans
      ((dens.linear_bits big (by decide)).trans (finer _ _ e))
  obtain ⟨j,E,e₁,e₂,e₃,u,B,L,R,sub,ep,room,tr,d,rank,_,stable⟩ :=
    selection_from_rank (innerSchedule big) (le_of_not_ge large) pos
      (Dense.from_rank (pow_add t 250701 206399).le val)
  have ix : j*t^203300 < t^250701 := by omega
  obtain ⟨ct,dt⟩ := inner_shift big j
  refine ⟨E,e₁,e₂,e₃,_,t^79910+j,203300,(innerSchedule big).ρ j,u,B,
    (le_trans (by omega : finrank ℝ E ≤ t^250701) (Nat.pow_le_pow_right tp (by decide))),
    inner_index ix,inner_rank big rank,Or.inl rfl,inner_width big ix,
    d.linear_bits big (by decide),?_,ctrl.pass (L := L) (R := R) sub ?_ (outer_move big hi j)⟩
  · rw [ct]
    exact second_stable big stable
  rwa [dt]

end BGT.Gap.Power.Rotations
