/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankBlock

/-! The stopping block has the required density at its chosen threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem rank_stop (dim : finrank ℝ F ≤ t^3000001) (idx : i < stageCount t)
    (bits : t^4536000 ≤ 32*t^3000001*finrank ℝ F)
    (dens : Dense (t^3000001) (t^4536000) (finrank ℝ F)
      (finrank ℝ F) (price s A ((outer big).ρ i)))
    (reserve : i+t^718000 < stageCount t ∨ i+t^681500 < stageCount t ∧
      t^4570000 ≤ 32*t^3000001*finrank ℝ F ∧ Dense (t^3000001) (t^4570000)
        (finrank ℝ F) (finrank ℝ F) (price s A ((outer big).ρ i)) ∨
      i+t^521500 < stageCount t ∧
      t^4644000 ≤ 32*t^3000001*finrank ℝ F ∧ Dense (t^3000001) (t^4644000)
        (finrank ℝ F) (finrank ℝ F) (price s A ((outer big).ρ i)))
    (stop : ¬ ConvexSplit (outer big) (t^1533949) t blockRank i s A) (ctrl : Pressure big i s A 2) :
    SecondBlock big i (blockRank (Nat.log t (finrank ℝ F))) ((outer big).ρ i) s A := by
  have p : 0 < t := by omega
  have hi : i*t^2262991 < t^3000001 := by
    refine (Nat.mul_lt_mul_of_pos_right idx (by positivity : 0 < t^2262991)).trans_eq ?_
    unfold stageCount
    rw [← pow_add]
  have width := outer_width big hi
  refine ⟨dim,idx,?_,rank_entry big _ bits,rfl,by linarith only [width],by linarith only [width],
    dens.linear_bits big (by decide),second_stable big stop,ctrl.weaken⟩
  exact reserve.imp_right fun both => both.imp
    (fun h => ⟨h.1,dense_entry big _ h.2.1,h.2.2.linear_bits big (by decide)⟩)
    (fun h => ⟨h.1,last_entry big _ h.2.1,h.2.2.linear_bits big (by decide)⟩)

end BGT.Gap.Power.Rotations
